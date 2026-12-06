# Numerical certificates for restarted Krylov methods

Proposition 8.1 of the paper gives the positive definite CG example at restart length four. The [quantitative supplement](../supplement/quantitative-supplement.pdf) contains the bounds for the two contractions that determine this example. Equation numbers beginning with S and Lemmas 3.1–7.1 below refer to the supplement. For the indefinite Hermitian example, Lemma 9.5 of the paper uses a separate quartic crossing. Run both certificates and the symbolic checks with [verify.sh](verify.sh).

## Conventions

Polynomial coefficients are listed in ascending powers of the variable. The input polynomials, parameter intervals and interval endpoints are rational. The restart-four programs use integer and rational arithmetic for their assertions. For a function $f(a,q)$, the five entries of its jet are $(f,f_a,f_{aa},f_q,f_{aq})$. The coupling calculation encloses all five. Differentiation in $a$ leaves only $(f_a,f_{aa},f_{aq})$ available as the value and two first derivatives of $f_a$. The program marks the two unavailable entries `None` and carries them through subsequent arithmetic. The crossing test uses only the value and first derivatives of its scalar function. Decimal intervals in the program output round the lower endpoint down and the upper endpoint up.

The external nodes occur in the order `h_-, h_+`. In the coupling matrix `Tmatrix`, each row corresponds to the growth rate at the target node and each column to the mass at the perturbed node. Its entry in row `h` and column `g` is `d_h[V_g]`. The diagonal entries are negative and the off-diagonal entries are positive.

## Coupling identities

For a target node $h$ let $r_a(h)=(\Delta(h)-\Delta(a))/(h-a)$. The three formulas below use the same coefficient $(V_g)_C$.

| Supplement | Identity |
|---|---|
| (S.3.9) | $\Delta(h)(V_g)^H(h)=p_g(h)Q_q(h)+P(h)q_g(h)-(V_g)_C-A_g r_a(h)$. |
| (S.3.10) | $d_h[V_g]=(-2/C)\{\Delta(h)(V_g)^H(h)+2(V_g)_C\}$. |
| (S.3.10a) | Substitution gives $d_h[V_g]=(-2/C)\{p_g(h)Q_q(h)+P(h)q_g(h)+(V_g)_C-A_g r_a(h)\}$. |

The exact identities follow from polynomial division and substitution in the supplement. The [coupling program][coupling] constructs the polynomial numerator in (S.3.9), divides by $\Delta$, and evaluates (S.3.10) and (S.3.10a) on the parameter box. For the division in (S.3.9), the remainder intervals for the values and their four derivatives all contain zero. The program checks that the jet intervals for the two formulas and the entries of `Tmatrix` overlap pairwise. It also checks the strict sign of each entry.

## Root isolation and the equilibrium branch

| Supplement | Assertion | Program |
|---|---|---|
| (S.3.3)–(S.3.4) | Sturm counts, endpoint signs and derivative intervals isolate the roots of both polynomial families and justify continuation of the six core nodes and the two external nodes over the parameter interval. | [Hopf crossing][hopf] |
| Lemma 3.1 | The difference of the two growth rates has opposite signs at the endpoints of the interval for $a$, and its derivative with respect to $a$ is strictly negative throughout. These bounds determine the branch $a=\alpha(q)$. | [Hopf crossing][hopf] |
| Lemma 3.1 and (S.4.3) | Every core weight exceeds $2^{-19}$, $c_->2^{-15}$ and $c_+>1/4$. The distance of $q_*$ from either endpoint is greater than $2^{-41}$. The branch has a margin greater than $2^{-24}$ in the $a$-interval. | [Hopf crossing][hopf], [local bounds][local] |
| (S.3.15) | The discriminant of the quadratic in $\theta$ is below $-55.40$. The interval for $\omega_*^2$ lies strictly between $(93/25)^2$ and $(931/250)^2$. | [Hopf crossing][hopf], [scalar eigenvector][scalar] |
| (S.3.16) | The scalar crossing function has opposite signs at the endpoints of the Hopf interval. Its derivative along the equilibrium branch lies between $109.89$ and $110.82$. The resulting lower bound on the absolute crossing speed exceeds $1.94$. | [Hopf crossing][hopf] |

## Weight coordinates and the two-restart map

| Supplement | Assertion | Program |
|---|---|---|
| (S.3.5) and the definition of $s_1$ before (S.4.2) | On the $P$-phase, the slope of the first core weight with respect to $a$ exceeds $1/16$. | [Local bounds][local] |
| (S.3.14)–(S.3.14e), (S.4.21)–(S.4.22) | For the two $9\times9$ phase systems, the inverse of each midpoint matrix gives a Neumann-series bound. The recursion through phases $P,Q,P$ encloses the quadratic coefficients $\beta$ and $\mathbf q$ in `return_beta` and `return_q`. | [Local bounds][local], [coefficient recursion][lift] |
| Matrix preceding (S.4.2a) and Lemma 5.1, (S.5.5) | For $q\in Q_H$ and $0.2952193\le a\le0.29521955$, reduction of the first variation modulo $P$ encloses all sixteen entries of $J_{\rm lift}$. The inverse of the midpoint matrix gives a Neumann defect below $1/4$ and an inverse row-sum bound below $2^{20}$. The three-phase recursion uses the tighter enclosure of $a=\alpha(q)$. | [Coefficient recursion][lift] |
| (S.4.2a), (S.4.2e), (S.5.1)–(S.5.2) | The derivative from polynomial coordinates to weight coordinates uses the permutation $(u,B_C,B_0,B_1)\mapsto(B_C,B_0,B_1,u)$. The program bounds the uncentred equilibrium, the norm of this derivative and the norm of the transformed Hopf eigenvector. | [Change of coordinates][tangent] |
| (S.4.9)–(S.4.10) | A lower bound on the derivative of the defining polynomial with respect to its root, together with upper bounds on polynomial derivatives, gives five root-derivative bounds by implicit differentiation. | [Local bounds][local] |
| (S.3.5), (S.4.2), (S.4.12) | Integer exponent comparisons bound the derivatives through order five of the weights, the coordinate map and its inverse. | [Counterexample bounds][bounds] |
| Proof of Lemma 4.1, Gram matrix and residual normalisation | For the translated Gram matrix, the determinant exceeds $2^{-76}$ and the trace is below $2^{26}$. A Neumann estimate bounds the inverse after signed perturbations by $2^{164}$. The proof of Lemma 4.1 bounds the change in the residual factors and in the normalisation denominator over each of the two restarts. Subtracting these bounds from the corresponding lower bounds on the fixed family gives $\lvert p_w(\lambda_i)\rvert,\lvert p_{T_4w}(\lambda_i)\rvert>2^{-31}$ and a normalisation denominator greater than $2^{-80}$ at both restarts. | [Local bounds][local], [counterexample bounds][bounds] |
| (S.4.4), (S.4.8), (S.4.18) | Integer exponent comparisons bound the derivatives of a single restart and of the two-restart map through order five, the leading vector field through order three, and the remainder through order one. | [Counterexample bounds][bounds] |
| (S.5.13)–(S.5.14) | The scalar Jacobian block estimates, a determinant lower bound and a resolvent bound control the scalar Hopf eigenvector normalised to have $a$-component one. | [Scalar eigenvector][scalar] |

## Periodic orbit and shadowing

Sections 6 and 7 of the supplement give the two contraction arguments. The [counterexample bounds][bounds] check the integer exponent inequalities used in each argument.

| Supplement | Bounds checked |
|---|---|
| Lemma 6.1, (S.6.4)–(S.6.14) | Spectral projectors, derivatives of the equilibrium, the inverse of the linearised periodic-orbit equation, the Sobolev estimates, the radius of the ball and the contraction constant. |
| Lemma 7.1, (S.7.4c), (S.7.7)–(S.7.15b) | Perturbation bounds for the Floquet representation, the size of the neighbourhood, the nonlinear and remainder bounds, and the four inequalities in (S.7.14) for the shadowing contraction. |

## The indefinite Hermitian example

For each of the two levels $PQ=\pm1$, the [quartic certificate][mixed] isolates eight simple real roots throughout the parameter interval. It checks that the fixed-point map for the equilibrium and crossing equations maps the square of radius $10^{-23}$ strictly into itself, with derivative norm below $10^{-4}$. At its unique fixed point, the derivative of the crossing function along the equilibrium branch lies between $-5$ and $-3$. The program also checks the intervals for the masses and the strict sign conditions on both phases in Lemma 9.5 of the paper.

## Program dependencies

The [Hopf crossing program][hopf] isolates the roots and computes the coupling matrix from the rational polynomial coefficients. The [coupling program][coupling] uses the same root and interval routines to check its entries. The [local bounds][local], [coefficient recursion][lift] and [scalar eigenvector][scalar] use the data from the Hopf calculation. The [change of coordinates][tangent] combines their results, and the [counterexample bounds][bounds] apply them to the two contractions.

The [symbolic checks][symbolic] use SymPy to verify the determinant identity for the equilibrium equations, the similarity between the reduced Jacobian and the certificate matrix in Lemma 6.1 of the paper, the normalisation of each added pair of roots in Lemma 6.2, and the differential of the two-restart map. For the characteristic-polynomial reduction, the program uses three integer examples for each $d=3,4,5,6$, with random seed `20260825`. For the Chebyshev construction it checks the Newton-sum degree bound for $1\le d\le8$ and every $1\le m\le4d-1$. It also checks the integer exponents in the two contractions. Section 3 of the supplement derives the full scalar characteristic polynomial at restart length four. Section 8 of the paper proves the Newton-sum degree bound for every degree.

[hopf]: evidence/launch/all_s_s4_transverse_hopf_exact.py
[coupling]: evidence/launch/all_s_s4_coupling_identity_exact.py
[local]: evidence/launch/all_s_s4_local_majorants_exact.py
[lift]: evidence/launch/all_s_s4_intrinsic_lift_exact.py
[scalar]: evidence/launch/all_s_s4_scalar_hopf_vector_exact.py
[tangent]: evidence/launch/all_s_s4_scalar_to_raw_tangent_exact.py
[bounds]: evidence/launch/all_s_s4_explicit_counterexample_checker.py
[symbolic]: evidence/launch/independent_all_s_symbolic_checks.py
[mixed]: evidence/launch/check_mixed_hopf.py
