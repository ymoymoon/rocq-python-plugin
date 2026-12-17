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

## 変換

`translate_aux e Γ`。ここで `Γ : list string` とし、`e` の自由な変数添字は `Γ` の範囲内にある。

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
      (lambda x: (translate_aux e₂ (x :: Γ)))(translate_aux e₁ Γ)                          (x ∉ Γ)
  | constr(e₁, …, eₙ) =>
      (constr, translate_aux e₁ Γ, …, translate_aux eₙ Γ)
```

$$
\operatorname{translate}(e)
:=\operatorname{translate\_aux}(e,[]).
$$

## 示したい定理

閉じた MiniML の式 $e$、MiniML の値 $v$ について、

$$
e\Downarrow v
\Longrightarrow
\exists v',\quad
\operatorname{translate}(e)\Downarrow v'
\;\land\;
\operatorname{translate}(v)\equiv_\alpha v'.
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

評価 $e\Downarrow v$ に関する帰納法。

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

のとき、$v':=\operatorname{translate}(e)$ とすれば、

$$
\texttt{lambda }x\texttt{: }
\operatorname{translate\_aux}(e',[x])
\Downarrow
\texttt{lambda }x\texttt{: }
\operatorname{translate\_aux}(e',[x])
$$

でよい。

### (iii) magic

$$
\frac{e'\Downarrow v}{\mathrm{magic}\ e'\Downarrow v}
$$

のとき、帰納法より、ある $v_1$ が存在して、

$$
\operatorname{translate}(e')\Downarrow v_1,
\qquad
\operatorname{translate}(v)\equiv_\alpha v_1.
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
\operatorname{translate}(e_i)\Downarrow v_i',
\qquad
\operatorname{translate}(v_i)\equiv_\alpha v_i'.
$$

$v':=(\mathrm{constr},v_1',\ldots,v_n')$ とおけばよい。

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
\operatorname{translate}(e_i)\Downarrow v_i'
\quad(i=1,2),
$$

$$
v_1'\equiv_\alpha
\texttt{lambda }x\texttt{: }
\operatorname{translate\_aux}(e_1',[x]),
\qquad
v_2'\equiv_\alpha\operatorname{translate}(v_2),
$$

$$
\operatorname{translate}(e_1'[1\mapsto v_2])\Downarrow v_3',
\qquad
v_3'\equiv_\alpha\operatorname{translate}(v).
$$

**補題：**

$$
\operatorname{translate\_aux}(e[1\mapsto v],\Gamma)
\equiv_\alpha
\bigl(\operatorname{translate\_aux}(e,x::\Gamma)\bigr)
[x\mapsto\operatorname{translate}(v)].
$$

これを認めれば、$v':=v_3'$ とおくと、
$v'\equiv_\alpha\operatorname{translate}(v)$ であり、

$$
(\operatorname{translate}(e_1))
(\operatorname{translate}(e_2))\Downarrow v'
$$

が言える。なぜなら、

$$
\operatorname{translate}(e_1)\Downarrow
\texttt{lambda }x\texttt{: }
\operatorname{translate\_aux}(e_1',[x]),
$$

$$
\operatorname{translate}(e_2)\Downarrow
\operatorname{translate}(v_2),
$$

$$
\bigl(\operatorname{translate\_aux}(e_1',[x])\bigr)
[x\mapsto\operatorname{translate}(v_2)]\Downarrow v'
$$

が、α同値を無視して成立するため。

### (vi) let

$$
\frac{
e_1\Downarrow v_1
\qquad e_2[1\mapsto v_1]\Downarrow v
}{\mathrm{let}\ {:=}\ e_1\ \mathrm{in}\ e_2\Downarrow v}
$$

のとき、(v) と同じ $v_2',v_3'$ をとり、同じ補題を用いればよい。
