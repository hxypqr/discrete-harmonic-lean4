# Local regular estimates and the rectangular estimate

This note follows the proof of `Packet.integrated` in [Assembly](PlanarHarmonic/Assembly.lean). All of the estimates used by that theorem are proved internally. The informal constants below may depend on the fixed regular gap ε. The numerical slope cap is 1120.

## 1. Scales and operators

Use the ordered case |u| ≤ |b| and write

$$
(A,B,S,T)=(\cosh u,\cosh b,\sinh u,\sinh b), \qquad
(X,Y)=(\cos\theta,\cos\psi), \qquad t=|\sin\theta|.
$$

Here (θ,ψ) is a mode in `Mode.lean`. The regular gap and `lower_frequency` give $|u|+|b|\lesssim t$. Thus $|S|+|T|\lesssim t$ and $0\le A+B-2\lesssim t^2$, by $\cosh u-1=\sinh^2u/(\cosh u+1)$ and its counterpart for b. Take $tr\ge D$ for D sufficiently large, so $1/r\le t\le1$. Write $C_i,D_i$ for the half-sum and half-difference of shifts by $\pm e_i$, and set

$$
L=AC_1+BC_2-2I+SD_1+TD_2,\qquad
E_1=C_1-XI,\qquad E_2=C_2-YI.
$$

These are commuting operators, and the tilted equation is $Lg=0$. Norms below are counting-measure norms. Let $K_s$ be the taxicab diamond of radius s. Use nested diamonds between $K_{3r}$ and $K_{4r}$, with each fixed gap a positive constant times r. For example, twenty equal increments suffice for the finite number of applications below. Increase D to absorb fixed shifts of one or two lattice sites.

## 2. A sum of squares in physical space

[SumSquares](PlanarHarmonic/SumSquares.lean) and [Multiplier](PlanarHarmonic/Multiplier.lean) prove an exact identity for every finitely supported real field f. Write $T_i$ for forward shifts, $a=\cosh((u-b)/2)$ and $c=\cosh((u+b)/2)$. Then

$$
\|Lf\|_2^2 =
\|(C_1-C_2-(A-B)I)f\|_2^2 +
\|[a(I+T_1T_2)-c(T_1+T_2)]f\|_2^2 .
$$

The proof expands the squares and reindexes the finite correlation sums. The second square identity splits L into the symmetric and skew parts, whose inner product vanishes. The character equations and a scalar convexity inequality now give

$$
\|E_i f\|_2^2\le\|Lf\|_2^2.
$$

This establishes the multiplier bound with constant one. It needs no external Fourier theorem.

## 3. The local energy estimate

[SiteEnergy](PlanarHarmonic/SiteEnergy.lean) uses the weights $w_h=e^{\pm u}/2,e^{\pm b}/2$ for the four signed unit steps. Let $m=A+B$, and $\Gamma(f)=\sum_h w_h(f(\cdot+h)-f)^2$. For $Lf=0$ and a finitely supported test field ξ, Lean proves

$$
\sum \xi\,\Gamma(f) = \sum (L^*\xi + (m-2)\xi) f^2.
$$

[Commutator](PlanarHarmonic/Commutator.lean) applies the weighted Cauchy–Schwarz inequality to the product with another cutoff χ,

$$
|L(\chi f)|^2\le 2|(L-(m-2)I)\chi|^2 f^2+2\Gamma(\chi)\Gamma(f).
$$

[Smooth](PlanarHarmonic/Smooth.lean) constructs χ using four translates and reflections of a quadratic spline in the coordinates $x_1\pm x_2$. For a transition width $2n$, the first and second differences are at most $3280/n$ and $3280/n^2$. A larger cutoff ξ is one wherever $\Gamma(\chi)$ can be nonzero. Set $d=1/n$ and

$$
B_d=3280[m d^2+(|S|+|T|)d],\qquad
F_d=2B_d^2+2m(3280d)^2[B_d+2(m-2)] .
$$

[LocalCosine](PlanarHarmonic/LocalCosine.lean) proves for every integer $n\ge1$ and each coordinate i that

$$
\sum_{K_s}|E_i f|^2\le F_d\sum_{K_{s+4n+4}}|f|^2.
$$

This estimate is unconditional under the tilted equation and the symbol-zero equations. All identities, cutoff constructions and the displayed local bound in Sections 2 and 3 are checked in Lean.

### Scaling and iteration

For $tr\ge1000$, choose $n=\lfloor r/200\rfloor$. The integer inequalities give $4n+4\le\lfloor r/20\rfloor$ and $1/n\le400/r$. [CollarFactor](PlanarHarmonic/CollarFactor.lean) bounds $|S|+|T|$ directly using the mode and the regular gap. It controls $F_d$ by a constant times $(t/r)^2$. [CollarDrift](PlanarHarmonic/CollarDrift.lean) estimates the squared first difference by the energy. [Collar](PlanarHarmonic/Collar.lean) combines these estimates into a single coefficient $K\ge1$ independent of r, M and g. The two error factors are $(Kt/r)^2$ and the first difference factor is $(Kt)^2$ on squared norms. [Iterate](PlanarHarmonic/Iterate.lean) bounds the eight required squared sums on the diamond of radius $3r$ from the squared sum on radius $3r+\lfloor r/2\rfloor$.

## 4. Assembly of the rectangular bounds

For a tilted solution f, put $P(f)=\operatorname{stepCost}(f,\sin\theta,\psi,e_2)$, the sum of the two absolute vertical rotation errors. The pointwise lemma `controlled_step` applies with the following nonnegative majorant in place of its parameter M,

$$
\frac{|E_1 f|+|E_2 f|+|E_1f(\cdot+e_1)|+|E_1 f(\cdot-e_1)|}{t}
+\frac{|E_1 D_1 f|+|E_2 D_1 f|}{t^2}.
$$

In particular P is bounded by twice this expression times $3+2\cosh(1120)$. Every field to which a difference or a cosine error has been applied still solves the tilted equation. Iterating the previous two estimates on nested diamonds now gives

$$
\|\operatorname{amp}(f)\|_{2,U}+r\|P(f)\|_{2,U}
\lesssim \|f\|_{2,V}.
$$

Here the amplitude is $|f|+|D_1 f|/t$. The rectangle side in `IntegratedEstimate` is $q=\lfloor r/4\rfloor$. If the starting point has taxicab radius at most $2r$, the rectangles starting there and one site to the right fit inside $K_{3r}$. Cauchy–Schwarz on $q^2$ points bounds the rectangular sum for f by $Cq\|f\|_{2,V}$. Apply the cosine-error estimate once for $f=E_i g$ and twice for $f=E_1 E_i g$, reserving the outer diamonds for these applications. Since $|g|\le M$ in $K_{4r}$, its norm there is bounded by $(8r+1)M$. The two resulting bounds for the sums are

$$
CqtM,\qquad C(q/r)t^2 M\le Ct^2M .
$$

[RectTotal](PlanarHarmonic/RectTotal.lean) uses $C=1+K+4(3+2\cosh 1120)(4K+2K^2)$. A squared sum bounded by $U^2$ on the enlarged diamond yields the rectangular bound $CqU$. In [Assembly](PlanarHarmonic/Assembly.lean) the first application takes $U=9KtM$. Applying one further error costs another $Kt/r$. Since $q\le r$, the choice $D=\max(1000,9CK^2)$ gives all three inequalities in `IntegratedEstimate`. The input threshold 1000 is independent of D.
