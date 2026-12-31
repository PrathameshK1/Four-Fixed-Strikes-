# A direct proof of three-strike closure under maxima

[Strip.lean](Strip.lean) proves **Lower.stripClosure** over the reals. The proof works directly with the support comparisons in [Defs.lean](Defs.lean). It requires neither a description of the facets of the feasible polytope nor any calendar or endpoint assumptions.

## Statement

Fix $0\le A<B<C$ and $D>0$. Write $c_K(s)=(s-K)^+$ and

$$
 G=\{0,D,A,B,C,A+D,B+D,C+D\}, \qquad
 h=a c_A+b c_B+d c_C .
$$

Let $\ell(y)=(y-D)^+$ and $\psi_h(y)=\max_{\ell(y)\le s\le y}h(s)$. The formal definition takes the maximum over the two endpoints and the three strikes clipped into this strip. These marks suffice because $h$ is affine between its breakpoints.

A linear functional $L(f,u)$ uses the grid values of $f$ and a final slope $u$. The intended example is $\mathbb E f(Y)+ru$ for a grid law with excess $r$. Write $X_L(k)=L(c_k,1)$. A quote box $R$ determines the tests

$$
 L(\psi_h,a+b+d)\ \ge\
 \min_{v\in R}(a v_A+b v_B+d v_C) . \tag{1}
$$

Suppose $L,M$ satisfy all tests, and $N$ is another linear functional with

$$
 X_N(k)\ge\max(X_L(k),X_M(k))\quad (k\in\mathbb R),
 \qquad
 X_N(k)=\max(X_L(k),X_M(k))\quad(k\in G).
$$

**Then $N$ satisfies every test (1).** The proof does not need positivity of the functionals. For actual grid shadow curves the inequality off the grid follows by affine interpolation and the exterior slopes.

## 1. Two proof rules

[StripBase.lean](StripBase.lean) proves the following rules.

1. A comparison passes directly to $N$ when its support value is a linear combination of calls with at most one negative coefficient, that coefficient occurring at a grid knot. Choose $L$ or $M$ attaining the maximum at the negative term. Every other term can only improve. The positive terms may include non-grid strikes.
2. Add passing comparisons whenever the two coefficient vectors have compatible signs coordinatewise and the two payoffs admit a common maximizing mark at every grid shadow. Their box minima then add, their grid supports add, and their final slopes add.

These rules handle zero coefficients, zero-width quotes and coincident shifted knots.

## 2. Monotone cases and compatible splits

[StripMono.lean](StripMono.lean) uses the successive slopes $a,a+b,a+b+d$. If all are nonnegative, the upper endpoint maximizes. When both $b,d$ are negative, split off the increasing vertical $-b(c_A-c_B)$, leaving $(a+b)c_A+d c_C$. Both increasing pieces pass by rule 1. Otherwise there is at most one negative coefficient. If all slopes are nonpositive, the lower endpoint maximizes. The same direct proof works with shifted strikes for a single negative coefficient. When $a,b\le0$ and $d\ge0$, split the bid coefficient $d$ into $\min(d,-a)$ and the remainder, paired with $a$ and $b$ respectively. Both payoffs are nonincreasing and attain their maxima at the lower endpoint.

Two further splits reduce the remaining sign patterns.

* A negative last-strike call can be added to any passing comparison with nonpositive last coefficient and nonpositive final slope. Above $C$ the original payoff is nonincreasing, so a maximizing mark can be chosen at or below $C$ whenever the strip allows it. Otherwise the lower endpoint maximizes both payoffs.
* Adding $a(c_A-c_B)$ for $a\ge0$ to a passing payoff supported at $B,C$ with nonpositive coefficient at $B$ preserves the comparison. The new vertical is flat above $B$, while the old payoff vanishes below $B$. The clipped strike $B$ supplies a common optimizer if the old maximizing mark lies below $B$ in a strip crossing it.

The first split removes an excessive negative coefficient at $C$, stopping when either that coefficient or the remaining final slope is zero. The second handles $a\ge0>a+b$.

## 3. Two-call switches and three-call sums

[StripPair.lean](StripPair.lean) studies a payoff decreasing up to $J$ and increasing thereafter. If both endpoints tie at $t\in[J,J+D]$, the lower endpoint maximizes for $y\le t$ and the upper for $y\ge t$. Existence follows by continuity of the difference of endpoint payoffs. For $-p c_K+q c_J$ with $K\le J$ and $0\le p\le q$, the resulting support is

$$
 \begin{cases}
 (q-p)c_t,&t\le K+D,\\
 -p c_{K+D}+q c_t,&t\ge K+D .
 \end{cases}
$$

Both pass by rule 1. Write $v_K(t)=c_K(t)-c_{K+D}(t)$. For $t>K$ the same lower-before, upper-after prescription follows from $p v_K(t)=q v_J(t)$ even outside $[J,J+D]$. If $t\le J$, then $p=0$. If $t\ge J+D$, then $p=q$.

[StripCross.lean](StripCross.lean) uses this flexibility when $a<0$, $d\ge0$ and $a+b+d\ge0$. The difference between upper and lower endpoint payoffs is nonpositive at $B$ and nonnegative at $C+D$. A zero $t$ between them satisfies

$$
 (-a)v_A(t)=b v_B(t)+d v_C(t),\qquad v_A(t)>0 .
$$

If $b\ge0$, divide the ask magnitude $-a$ between the two bids by taking $b v_B(t)/v_A(t)$ and $d v_C(t)/v_A(t)$. Each magnitude is at most the corresponding bid coefficient. If $b\le0$, then $v_C(t)>0$. Divide the bid $d$ between the two asks by taking $(-a)v_A(t)/v_C(t)$ and $(-b)v_B(t)/v_C(t)$. Each bid piece covers its ask magnitude. The resulting pairs share the switch $t$, so rule 2 applies.

## 4. A valley followed by a reduced rising slope

It remains to consider $a\le0$, $d\le0$ and $a+b+d\ge0$. The payoff decreases to $B$ and increases thereafter. Write $U=A+D$ and choose a tied strip at $t\in[B,B+D]$. [StripValley.lean](StripValley.lean) proves three direct formulas.

| Position | Support |
|---|---|
| $t\le U$, $t\le C$ | $(a+b)c_t+d c_C$ |
| $C\le t\le U$ | $(a+b+d)c_t$ |
| $t\ge U$, $t\ge C$ | $a c_U+(b+d)c_t$ |

Each has at most one negative coefficient at a grid knot. The only interval still relevant is

$$
 l=\max(B,A+D)\le t\le \min(C,B+D)=r.
$$

Here the tie equation is $aD+b(t-B)=0$. At $t=l$ or $t=r$ either one of the direct formulas applies, or $t=B$ gives $a=0$, or $t=B+D$ gives $a+b=d=0$. These latter cases are monotone.

## 5. The empty interval between grid nodes

For $l<t<r$, [StripSplit.lean](StripSplit.lean) first disposes of $a+b=0$, which implies $d=0$. Otherwise define

$$
 b_1=b\frac{r-t}{r-l},\qquad b_2=b-b_1,\qquad
 a_1=-b_1\frac{l-B}{D},\qquad a_2=a-a_1,\qquad
 d_i=\frac{d}{a+b}(a_i+b_i).
$$

The two directions sum to the original and have its signs. Their tie equations are $a_1D+b_1(l-B)=0$ and $a_2D+b_2(r-B)=0$. In particular $a_i+b_i\ge0$ and $a_i+b_i+d_i\ge0$. Each direction therefore passes by the endpoint cases of §4.

The decisive use of three global strikes is that **no grid node lies strictly between $l$ and $r$**. At every grid node both directions admit the same maximizing endpoint, lower for $y\le l$ and upper for $y\ge r$. Rule 2 concludes the proof. A fourth strike or its shift can insert a node in that open interval, which is exactly what happens in the four-strike construction.

## Lean verification

Import **lower.Strip** and apply **Lower.stripClosure hA hB hC hD**. The exported theorem is unconditional apart from the four numerical inequalities and the hypotheses stated in **StripClosure**. Its axiom report consists of **propext**, **Classical.choice** and **Quot.sound**. The passage from quote-box feasibility to all support tests and the application to deletion faces are separate steps.
