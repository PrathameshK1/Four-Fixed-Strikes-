# A three-strike panel attaining depth two

Here is a panel with $e=3$, $D=6$, three actual strikes $6,9,13$ and adjusted strikes $A=3$, $B=6$, $C=10$. Put $U=9$. The shadow grid is $(0,3,6,9,10,12,16)$. Write $X_t(k)$ for the shadow call at date $t$, $P_t(k)$ for the adjusted settlement premium and $f_k(s)=(s-k)^+$. The following prices and masses are integers in units of $1/720$. The stock interval is $[8220,8400]/720$. Each quote gives a strike and its price on the specified side, with the other side $180/720=1/4$ away.

| Date | Bid | Ask |
|---|---|---|
| $O$ | $6\mapsto2880$ | $3\mapsto4080$ |
| $F$ | $3\mapsto5520$ | $10\mapsto720$ |
| $I$ | | $3\mapsto1920$ |
| $K$ | $6\mapsto3432$ | $10\mapsto720$ |
| $L$ | | $3\mapsto2028$ |

Two feasible assignments are given below. Their common means are $m_*=8400/720$ and $8346/720$, respectively. There is no excess. Each vector lists shadow probabilities at $0,3,9,10,16$ in that order, with zero elsewhere. The last two columns give the split amount for the corresponding assignment.

| Date | Reference weights | Lower-mean weights | Reference split | Lower-mean split |
|---|---|---|---:|---:|
| $O$ | $(0,0,240,240,240)$ | $(0,0,258,228,234)$ | $120$ | $135$ |
| $F$ | $(0,0,240,240,240)$ | $(6,0,198,282,234)$ | $120$ | $114$ |
| $I$ | $(0,0,240,240,240)$ | $(6,0,198,282,234)$ | | |
| $K$ | $(12,0,120,348,240)$ | $(16,3,77,390,234)$ | $120$ | $114$ |
| $L$ | $(12,0,120,348,240)$ | $(16,3,77,390,234)$ | | |

At $O$ take the lower mark below $10$, the upper mark above $10$, and the indicated mass at $(Y,S)=(10,10)$ with the rest of that atom at $(10,4)$. At $F,K$ use the upper mark except for the indicated mass at $(16,10)$. At $I,L$ use the lower mark everywhere. Direct substitution gives calendar order and the listed prices, except that the lower-mean assignment raises the premium at strike $6$ on date $K$ by $15/720$ within its interval.

Let $d_t(k)$ and $d_m$ denote differences of shadow values and mean from the reference. The identity

$$
 \min_{(y-6)^+\le s\le y}\big(2f_A(s)-3f_B(s)\big)
 = 2f_U(y)-3f_C(y)
$$

follows by comparing the strip endpoints. The minimum switches at $10$ and the reference marks at $O$ attain it. Thus the opening ask and bid imply $2d_O(U)\le3d_O(C)$. Since $X_O(U)\ge m-U$ with equality at the reference, we obtain the first two steps of

$$
 2d_m\le2d_O(U)\le3d_O(C)\le3d_F(C)\le3d_F(A)
 \le2d_m+d_F(U)\le2d_m .
$$

The other steps follow from calendar order, the upper vertical spread at $F$, the chord through $0,U$, and the ask at $I$ bounding $X_I(U)$. Each comparison is tight at the reference. Equality of the chord forces zero mass at $3,6$ on date $F$, and $d_F(U)=0$ gives $p_F(0)=-d_m/9$. Thus the first deletion fixes the mean at $m_*$. The reference survives this round. Its mass at zero is already zero on $O,F,I$, while the lower-mean witness has positive mass at $3$ on $K,L$. Both witnesses have positive mass at $16$ throughout.

On the surviving face, apply calendar order from $O$ to $K$, the upper vertical spread at $K$, the chord through $0,U$, and the ask at $L$. These comparisons give

$$
 0=3d_O(C)\le3d_K(C)\le3d_K(B)\le d_m+2d_K(U)\le0 .
$$

The chord now forces $p_K(3)=0$ and $p_K(0)=12/720>0$. The second round is fatal. The reference has positive terminal mass away from zero, so [Liu’s Proposition 37.1](https://doi.org/10.5281/zenodo.25650758) gives a minimum menu of three members. The [integer checker](three_strikes.py) verifies both witnesses, the strip comparisons and every comparison value used above.

**Formal scope.** [ThreeStrikes.lean](ThreeStrikes.lean) proves this example has first empty face exactly two. The formal model includes unrestricted nonnegative real masses and excess, every grid calendar comparison, the initial interval and simultaneous deletions at all five dates. It checks both joint assignments and the positive terminal mass away from zero.
