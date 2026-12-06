module

public import ProofProject.HopfQuadraticRootAlgebra
public import ProofProject.HopfSpectralRootBranch
public import ProofProject.RealHopfPairCharpoly
public import ProofProject.Definitions

@[expose] public section


/-!
# The certified Hopf functional along a real spectral branch

The characteristic factorization forces every nearby nonreal Hopf pair to
lie in its quadratic `theta` factor.  Thus the specified scalar functional is
the elementary crossing expression used by the shooting argument.
-/

namespace ProofProject

noncomputable section

open Polynomial
open Filter

/-- Along any nonreal real-Hopf eigenpair of the certified scalar Jacobian,
the specified scalar Hopf functional is exactly the crossing expression. -/
theorem restartFourHopfFunctional_eq_crossingExpression_of_realHopfPair
    {d : RestartFourAlgebraicData} {q sigma omega : ℝ}
    {u v : Fin 7 → ℝ}
    (hchar : (restartFourScalarJacobian d q).charpoly =
      restartFourExpectedCharpoly d q)
    (hb : omega * (2 * sigma - 1) ≠ 0)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d q).mulVec u =
      sigma • u - omega • v)
    (hv : (restartFourScalarJacobian d q).mulVec v =
      omega • u + sigma • v) :
    restartFourHopfFunctional d q =
      sigma ^ 2 - sigma - omega ^ 2 +
        (omega * (2 * sigma - 1)) ^ 2 := by
  let A := restartFourScalarJacobian d q
  let lambda : ℂ := (sigma : ℂ) + (omega : ℂ) * Complex.I
  let theta : ℂ := lambda * (lambda - 1)
  have homega : omega ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have hroot := complex_charpoly_isRoot_of_realHopfPair
    A sigma omega u v hnonzero (by simpa only [A] using hu)
      (by simpa only [A] using hv)
  rw [Matrix.charpoly_map, show A.charpoly = restartFourExpectedCharpoly d q by
    simpa only [A] using hchar] at hroot
  have hlambda_ne_real (r : ℝ) : lambda ≠ (r : ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    simp [lambda] at hi
    exact homega hi
  have hproduct :
      (lambda + 1) * (lambda - 1) * (lambda - 2) *
        (theta ^ 2 - (restartFourThetaTrace d q : ℂ) * theta +
          (restartFourThetaConstant d q : ℂ)) = 0 := by
    simpa [Polynomial.IsRoot, restartFourExpectedCharpoly, theta,
      lambda] using hroot
  have hminus : lambda + 1 ≠ 0 := by
    intro h
    apply hlambda_ne_real (-1)
    calc
      lambda = (lambda + 1) - 1 := by ring
      _ = ((-1 : ℝ) : ℂ) := by rw [h]; norm_num
  have hone : lambda - 1 ≠ 0 := sub_ne_zero.mpr (hlambda_ne_real 1)
  have htwo : lambda - 2 ≠ 0 := sub_ne_zero.mpr (hlambda_ne_real 2)
  have hprefix : (lambda + 1) * (lambda - 1) * (lambda - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hminus hone) htwo
  have hquadratic :
      theta ^ 2 - (restartFourThetaTrace d q : ℂ) * theta +
        (restartFourThetaConstant d q : ℂ) = 0 := by
    exact (mul_eq_zero.mp hproduct).resolve_left hprefix
  have halgebra :=
    hopfFunctional_eq_crossingExpression_of_complexQuadraticRoot
      (restartFourThetaTrace d q) (restartFourThetaConstant d q)
      sigma omega (by simpa only [theta, lambda] using hquadratic) hb
  simpa [restartFourHopfFunctional, restartFourThetaDiscriminant] using halgebra

/-- Germ form used by the shooting proof: pointwise characteristic and
eigenpair identities promote directly to equality of the two scalar
crossing germs. -/
theorem restartFourHopfFunctional_comp_eventuallyEq_crossingExpression
    {d : RestartFourAlgebraicData}
    (sigma omega : ℝ → ℝ) (u v : ℝ → Fin 7 → ℝ)
    (hchar : ∀ᶠ mu in nhds 0,
      (restartFourScalarJacobian d (d.qStar + mu)).charpoly =
        restartFourExpectedCharpoly d (d.qStar + mu))
    (hb : ∀ᶠ mu in nhds 0,
      omega mu * (2 * sigma mu - 1) ≠ 0)
    (hnonzero : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0)
    (hu : ∀ᶠ mu in nhds 0,
      (restartFourScalarJacobian d (d.qStar + mu)).mulVec (u mu) =
        sigma mu • u mu - omega mu • v mu)
    (hv : ∀ᶠ mu in nhds 0,
      (restartFourScalarJacobian d (d.qStar + mu)).mulVec (v mu) =
        omega mu • u mu + sigma mu • v mu) :
    (fun mu => restartFourHopfFunctional d (d.qStar + mu)) =ᶠ[nhds 0]
      hopfSpectralCrossingExpression sigma omega := by
  filter_upwards [hchar, hb, hnonzero, hu, hv]
    with mu hcharMu hbMu hnonzeroMu huMu hvMu
  exact restartFourHopfFunctional_eq_crossingExpression_of_realHopfPair
    hcharMu hbMu hnonzeroMu huMu hvMu

end

end ProofProject
