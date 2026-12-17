# MiniML から MiniPython への変換

## 構文

### MiniML

$$
\begin{aligned}
e ::= {}& x_n \quad(n\geq 1)\\
  \mid{}& e\ e\\
  \mid{}& \lambda.e\\
  \mid{}& \mathrm{dummy}\\
  \mid{}& n \quad(n\in\mathbb Z)\\
  \mid{}& \mathrm{magic}\ e\\
  \mid{}& \mathrm{let}\ {:=}\ e\ \mathrm{in}\ e\\
  \mid{}& \mathrm{constr}(e,\ldots,e)
       \quad(\mathrm{constr}\in\mathrm{string})
\end{aligned}
$$

### MiniPython

$$
\begin{aligned}
e ::= {}& x\\
  \mid{}& e(e)\\
  \mid{}& \texttt{lambda }x\texttt{: }e\\
  \mid{}& \texttt{None}\\
  \mid{}& n \quad(n\in\mathbb Z)\\
  \mid{}& s \quad(s\in\mathrm{string})\\
  \mid{}& (e,\ldots,e)\\
  \mid{}& e[e]
\end{aligned}
$$

## 代入と意味論

MiniML の値：

$$
v ::= \lambda.e
\mid \mathrm{dummy}
\mid n
\mid \mathrm{constr}(v_1,\ldots,v_n).
$$

MiniPython の値：

$$
v ::= \texttt{lambda }x\texttt{: }e
\mid \texttt{None}
\mid n
\mid s
\mid (v_1,\ldots,v_n).
$$

いずれも式の一部である。

両側の評価は代入による call-by-value とする。MiniML の閉性は自由な de Bruijn 添字がないこと、MiniPython の閉性は自由な変数名がないことをいう。以下、評価する初期項は閉じているとし、代入する値も閉じているとする。

### MiniML の代入

$e[k\mapsto v]$ は、$k\geq 1$、$v$ が閉じた値のとき、次のように定義する。対象の束縛を取り除き、その外側の添字を1減らす。

```text
e[k ↦ v] :=
  match e with
  | x_n => if n < k then x_n
           else if n = k then v
           else x_(n-1)
  | e₁ e₂ => (e₁[k ↦ v]) (e₂[k ↦ v])
  | λ.e' => λ.(e'[k+1 ↦ v])
  | dummy => dummy
  | n => n
  | magic e' => magic (e'[k ↦ v])
  | let := e₁ in e₂ => let := e₁[k ↦ v] in e₂[k+1 ↦ v]
  | constr(e₁, …, eₙ) => constr(e₁[k ↦ v], …, eₙ[k ↦ v])
```

> **コメント：添字が代入位置より大きい場合**
>
> 閉じたラムダへの適用など、以下の評価中に行う代入では `n > k` は現れない。一般の開いた本体に対しても代入を定義できるよう、この場合も残している。

### MiniML の評価

$$
\frac{}{\lambda.e\Downarrow\lambda.e}
\qquad
\frac{}{\mathrm{dummy}\Downarrow\mathrm{dummy}}
\qquad
\frac{}{n\Downarrow n}
$$

$$
\frac{
e_1\Downarrow\lambda.e'
\qquad e_2\Downarrow v'
\qquad e'[1\mapsto v']\Downarrow v
}{e_1\ e_2\Downarrow v}
$$

$$
\frac{e\Downarrow v}{\mathrm{magic}\ e\Downarrow v}
$$

$$
\frac{
e_1\Downarrow v_1
\qquad e_2[1\mapsto v_1]\Downarrow v
}{\mathrm{let}\ {:=}\ e_1\ \mathrm{in}\ e_2\Downarrow v}
$$

$$
\frac{
e_1\Downarrow v_1\quad\cdots\quad e_n\Downarrow v_n
}{
\mathrm{constr}(e_1,\ldots,e_n)
\Downarrow\mathrm{constr}(v_1,\ldots,v_n)
}
$$

### MiniPython の代入

$e[x\mapsto v]$ は、$v$ が閉じた値のとき、次のように定義する。

```text
e[x ↦ v] :=
  match e with
  | x' => if x = x' then v else x'
  | e₁(e₂) => (e₁[x ↦ v])(e₂[x ↦ v])
  | lambda x': e' =>
      if x = x' then lambda x': e'
      else lambda x': (e'[x ↦ v])
  | None => None
  | n => n
  | s => s
  | (e₁, …, eₙ) => (e₁[x ↦ v], …, eₙ[x ↦ v])
  | e₁[e₂] => (e₁[x ↦ v])[e₂[x ↦ v]]
```

> **コメント：束縛変数の改名**
>
> 代入する値 `v` は閉じているため、自由変数の捕獲を避けるための改名は不要である。ただし、`x = x'` のときはラムダの本体へ代入しない。

### MiniPython の評価

$$
\frac{}{
\texttt{lambda }x\texttt{: }e
\Downarrow\texttt{lambda }x\texttt{: }e
}
\qquad
\frac{}{\texttt{None}\Downarrow\texttt{None}}
\qquad
\frac{}{n\Downarrow n}
\qquad
\frac{}{s\Downarrow s}
$$

$$
\frac{
e_1\Downarrow\texttt{lambda }x\texttt{: }e'
\qquad e_2\Downarrow v'
\qquad e'[x\mapsto v']\Downarrow v
}{e_1(e_2)\Downarrow v}
$$

$$
\frac{
e_1\Downarrow v_1\quad\cdots\quad e_n\Downarrow v_n
}{(e_1,\ldots,e_n)\Downarrow(v_1,\ldots,v_n)}
$$

このサブセットでは、タプルの添字は0始まりの非負整数とする。

$$
\frac{
e\Downarrow(v_0,\ldots,v_{n-1})
\qquad e'\Downarrow m
\qquad 0\leq m<n
}{e[e']\Downarrow v_m}
$$

両側とも変数単独の評価規則は設けない。ラムダの本体は適用されるまで評価しない。

## 変換

`translate_aux e Γ`。ここで `Γ : list string` は重複のない変数名のリストとし、`e` の自由な変数添字は `Γ` の範囲内にある。リストの先頭は最も内側の束縛に対応し、添字は1始まりとする。

変数名には Python の識別子として使える名前を用い、`Γ` にない名前を選ぶ方法を一つ固定する。以下、`T_Γ(e) := translate_aux e Γ`、`T(e) := translate e` とも書く。

```text
translate_aux e Γ :=
  match e with
  | x_n => Γ の n 番目の文字列
  | e₁ e₂ => (translate_aux e₁ Γ)(translate_aux e₂ Γ)
  | λ.e' => lambda x: (translate_aux e' (x :: Γ))    (x ∉ Γ)
  | dummy => None
  | n => n
  | magic e' => translate_aux e' Γ
  | let := e₁ in e₂ =>
      (lambda x: (translate_aux e₂ (x :: Γ)))(translate_aux e₁ Γ)
                                                        (x ∉ Γ)
  | constr(e₁, …, eₙ) =>
      (constr, translate_aux e₁ Γ, …, translate_aux eₙ Γ)
```

$$
\mathrm{translate}(e)
:=\mathrm{translate\_aux}(e,[]).
$$

コンストラクタの変換先の `constr` は変数ではなく、タグを表す文字列リテラルである。引数なしの場合は1要素タプル `(constr,)` とする。

## 示したい定理

閉じた MiniML の式 $e$、MiniML の値 $v$ について、

$$
e\Downarrow v
\Longrightarrow
\exists v',\quad
\mathrm{translate}(e)\Downarrow v'
\;\land\;
\mathrm{translate}(v)\equiv_\alpha v'.
$$

> **コメント：α同値が必要な例**
>
> $(\lambda.\lambda.x_1)\ 3$ の値を変換すると、
>
> ```text
> lambda x: x
> ```
>
> となる。一方、元の式を変換すると、
>
> ```text
> (lambda x: (lambda y: y))(3)
>   ⇓ lambda y: y
> ```
>
> となる。

## 証明

以下の補題を用いる。補題の証明は省略する。

**閉性の保存：** 両側とも、閉じた式の評価結果は閉じている。また、$\lambda.b$ が閉じており $v$ が閉じた値なら、$b[1\mapsto v]$ も閉じている。`let` の本体への代入についても同様である。変換については、閉じた MiniML の式を閉じた MiniPython の式へ、MiniML の値を MiniPython の値へ写す。

**代入と変換：** $\Gamma$ は重複のない名前のリスト、$x\notin\Gamma$、$e$ の自由な添字は $x::\Gamma$ の範囲内、$v$ は閉じた MiniML の値とする。このとき、

$$
T_\Gamma(e[1\mapsto v])
\equiv_\alpha
\bigl(T_{x::\Gamma}(e)\bigr)[x\mapsto T(v)].
$$

> **コメント：補題の証明に使う一般化**
>
> ラムダや `let` の本体へ進むため、代入位置を一般化する。$\Delta\mathbin{++}[x]\mathbin{++}\Theta$ が重複のない名前のリストで、$e$ の自由な添字がその範囲内にあり、$v$ が閉じた値なら、
>
> $$
> T_{\Delta\mathbin{++}\Theta}
>   (e[|\Delta|+1\mapsto v])
> \equiv_\alpha
> \bigl(T_{\Delta\mathbin{++}[x]\mathbin{++}\Theta}(e)\bigr)
> [x\mapsto T(v)].
> $$
>
> ここで $++$ はリストの連結を表す。

**α同値と評価・代入：** 閉じた MiniPython の式 $p,q$ について、

$$
p\equiv_\alpha q,\quad p\Downarrow w
\Longrightarrow
\exists w',\quad q\Downarrow w'\land w\equiv_\alpha w'.
$$

また、$\texttt{lambda }y\texttt{: }b\equiv_\alpha\texttt{lambda }x\texttt{: }c$ かつ閉じた値 $w\equiv_\alpha u$ なら、

$$
b[y\mapsto w]\equiv_\alpha c[x\mapsto u].
$$

以上を用い、評価 $e\Downarrow v$ に関する帰納法で示す。各帰納法の仮定には閉性の保存を用いて必要な閉性を与える。

### (i) dummy・整数

最後の規則が

$$
\mathrm{dummy}\Downarrow\mathrm{dummy},
\qquad n\Downarrow n
$$

のときは自明。

### (ii) ラムダ

$$
\lambda.e'\Downarrow\lambda.e'
$$

のとき、$v':=\mathrm{translate}(e)$ とすれば、

$$
\texttt{lambda }x\texttt{: }
\mathrm{translate\_aux}(e',[x])
\Downarrow
\texttt{lambda }x\texttt{: }
\mathrm{translate\_aux}(e',[x])
$$

でよい。

### (iii) magic

$$
\frac{e'\Downarrow v}{\mathrm{magic}\ e'\Downarrow v}
$$

のとき、帰納法より、ある $v_1$ が存在して、

$$
\mathrm{translate}(e')\Downarrow v_1,
\qquad
\mathrm{translate}(v)\equiv_\alpha v_1.
$$

$v':=v_1$ とおけばよい。

### (iv) コンストラクタ

$$
\frac{
e_1\Downarrow v_1\quad\cdots\quad e_n\Downarrow v_n
}{
\mathrm{constr}(e_1,\ldots,e_n)
\Downarrow\mathrm{constr}(v_1,\ldots,v_n)
}
$$

のとき、帰納法より、ある $v_1',\ldots,v_n'$ が存在して、

$$
\mathrm{translate}(e_i)\Downarrow v_i',
\qquad
\mathrm{translate}(v_i)\equiv_\alpha v_i'.
$$

$v':=(\mathrm{constr},v_1',\ldots,v_n')$ とおけばよい。タプルの評価規則と、各成分のα同値から結論を得る。

### (v) 適用

$$
\frac{
e_1\Downarrow\lambda.e_1'
\qquad e_2\Downarrow v_2
\qquad e_1'[1\mapsto v_2]\Downarrow v
}{e_1\ e_2\Downarrow v}
$$

のとき、帰納法より、ある $v_1',v_2',v_3'$ が存在して、

$$
\mathrm{translate}(e_i)\Downarrow v_i'
\quad(i=1,2),
$$

$$
v_1'\equiv_\alpha
\texttt{lambda }x\texttt{: }
\mathrm{translate\_aux}(e_1',[x]),
\qquad
v_2'\equiv_\alpha\mathrm{translate}(v_2),
$$

$$
\mathrm{translate}(e_1'[1\mapsto v_2])\Downarrow v_3',
\qquad
v_3'\equiv_\alpha\mathrm{translate}(v).
$$

$v_1'$ はラムダにα同値なので、実際に $\texttt{lambda }y\texttt{: }b$ の形である。α同値と代入の補題、および代入と変換の補題により、

$$
b[y\mapsto v_2']
\equiv_\alpha
\bigl(T_{[x]}(e_1')\bigr)[x\mapsto T(v_2)]
\equiv_\alpha
T(e_1'[1\mapsto v_2]).
$$

右端は $v_3'$ に評価されるので、α同値と評価の補題により、ある $w$ が存在して、

$$
b[y\mapsto v_2']\Downarrow w,
\qquad w\equiv_\alpha v_3'.
$$

したがって、Python の適用規則により、

$$
(T(e_1))(T(e_2))\Downarrow w,
\qquad w\equiv_\alpha T(v).
$$

$v':=w$ とおけばよい。

### (vi) let

$$
\frac{
e_1\Downarrow v_1
\qquad e_2[1\mapsto v_1]\Downarrow v
}{\mathrm{let}\ {:=}\ e_1\ \mathrm{in}\ e_2\Downarrow v}
$$

のとき、帰納法より、ある $w_1,w_2$ が存在して、

$$
T(e_1)\Downarrow w_1,\qquad w_1\equiv_\alpha T(v_1),
$$

$$
T(e_2[1\mapsto v_1])\Downarrow w_2,
\qquad w_2\equiv_\alpha T(v).
$$

変換時に選んだ名前を $x$ とすると、代入のα同値の保存と代入と変換の補題により、

$$
\bigl(T_{[x]}(e_2)\bigr)[x\mapsto w_1]
\equiv_\alpha
T(e_2[1\mapsto v_1]).
$$

ここで代入のα同値の保存は、同じラムダを両辺に用いた上の補題の特殊な場合である。α同値と評価の補題から、左辺はある $w\equiv_\alpha w_2$ に評価される。したがって、Python の適用規則により、

$$
(\texttt{lambda }x\texttt{: }T_{[x]}(e_2))(T(e_1))
\Downarrow w,
\qquad w\equiv_\alpha T(v).
$$

$v':=w$ とおけばよい。
