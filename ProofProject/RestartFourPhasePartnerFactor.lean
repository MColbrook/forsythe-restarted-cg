module

public import ProofProject.RestartFourPhaseFactorCoordinates
public import ProofProject.GeneralMonicScaling

@[expose] public section


/-!
# The actual squared-weight partner in intrinsic phase coordinates

The outgoing quartic is constructed from the unnormalised squared phase
weight.  Its canonical orthogonality supplies exactly the four moments used
by `RestartFourPhaseFactorCoordinates`, with all probability and residual
normalisations cancelled before any calculation.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- The smallest unnormalised weight carrying the next canonical phase:
the coefficient-chart raw weight multiplied by the incoming monic phase
polynomial squared. -/
def restartFourPhasePartnerRawWeight
    (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ[X])
    (i : Fin 6) : ℝ :=
  restartFourPhaseCoefficientRawWeight d q a A i *
    A.eval (restartFourCoreRoot d q i) ^ 2

/-- The canonical outgoing quartic on the unnormalised partner weight. -/
def restartFourPhasePartnerPolynomial
    (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ[X]) : ℝ[X] :=
  canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
    (restartFourPhasePartnerRawWeight d q a A)

theorem restartFourPhasePartnerPolynomial_isMonicOfDegree
    (d : RestartFourAlgebraicData) (q a : ℝ) (A : ℝ[X]) :
    IsMonicOfDegree (restartFourPhasePartnerPolynomial d q a A) 4 := by
  unfold restartFourPhasePartnerPolynomial canonicalMonicPolynomial
  exact generalMonicPolynomial_isMonicOfDegree (by norm_num) _

/-- Canonical orthogonality of the outgoing quartic, after cancelling the
single incoming evaluation in the affine nodal identity, is precisely the phase-factor
moment system. -/
theorem restartFourPhasePartner_factor_moments
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q a A)).det ≠ 0) :
    ∀ j : Fin 4,
      ∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            A.eval (restartFourCoreRoot d q i) *
            (restartFourPhasePartnerPolynomial d q a A).eval
              (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ (j : ℕ) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) = 0 := by
  intro j
  have horth := canonicalMonicPolynomial_orthogonal_polynomial
    hdet (q := X ^ (j : ℕ)) (by simpa using j.isLt)
  have horth' :
      (∑ i : Fin 6,
        restartFourPhasePartnerRawWeight d q a A i *
          (restartFourPhasePartnerPolynomial d q a A).eval
            (restartFourCoreRoot d q i) *
          restartFourCoreRoot d q i ^ (j : ℕ)) = 0 := by
    simpa [restartFourPhasePartnerPolynomial] using horth
  rw [show (∑ i : Fin 6,
      (restartFourCoreRoot d q i - a) *
          A.eval (restartFourCoreRoot d q i) *
          (restartFourPhasePartnerPolynomial d q a A).eval
            (restartFourCoreRoot d q i) *
          restartFourCoreRoot d q i ^ (j : ℕ) /
        (restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i)) =
      ∑ i : Fin 6,
        restartFourPhasePartnerRawWeight d q a A i *
          (restartFourPhasePartnerPolynomial d q a A).eval
            (restartFourCoreRoot d q i) *
          restartFourCoreRoot d q i ^ (j : ℕ) by
    apply Finset.sum_congr rfl
    intro i _hi
    let xi := restartFourCoreRoot d q i
    let av := A.eval xi
    let dv := (restartFourDelta d q).derivative.eval xi
    let bv := (restartFourPhasePartnerPolynomial d q a A).eval xi
    have hav : av ≠ 0 := by simpa [av, xi] using hAeval i
    change (xi - a) * av * bv * xi ^ (j : ℕ) / dv =
      ((xi - a) / (av * dv) * av ^ 2) * bv * xi ^ (j : ℕ)
    simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
    calc
      (xi - a) * av * bv * xi ^ (j : ℕ) * dv⁻¹ =
          (av⁻¹ * av) *
            ((xi - a) * av * bv * xi ^ (j : ℕ) * dv⁻¹) := by
              rw [inv_mul_cancel₀ hav, one_mul]
      _ = (xi - a) * (dv⁻¹ * av⁻¹) * (av * av) * bv *
          xi ^ (j : ℕ) := by ring]
  exact horth'

/-- The exact one-block identity for the canonical partner. -/
theorem restartFourPhasePartner_coordinate_identity
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q a A)).det ≠ 0)
    (hC : restartFourPhaseFactorC d q a A
      (restartFourPhasePartnerPolynomial d q a A) ≠ 0) :
    restartFourPhaseFactorProduct a A
        (restartFourPhasePartnerPolynomial d q a A) =
      restartFourDelta d q *
          ((X - C a) * restartFourPhaseFactorH d q a A
              (restartFourPhasePartnerPolynomial d q a A) +
            C (restartFourPhaseFactorU d q a A
              (restartFourPhasePartnerPolynomial d q a A))) +
        C (restartFourPhaseFactorC d q a A
            (restartFourPhasePartnerPolynomial d q a A)) *
          (X - C (restartFourPhaseNextRecoveryRoot d q a A
            (restartFourPhasePartnerPolynomial d q a A))) := by
  exact restartFourPhaseFactor_coordinate_identity hcore
    (restartFourPhasePartner_factor_moments hAeval hdet) hC

theorem restartFourPhasePartnerH_natDegree_le_two
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hA : IsMonicOfDegree A 4) :
    (restartFourPhaseFactorH d q a A
      (restartFourPhasePartnerPolynomial d q a A)).natDegree ≤ 2 := by
  exact restartFourPhaseFactorH_natDegree_le_two hA.natDegree_eq.le
    (restartFourPhasePartnerPolynomial_isMonicOfDegree d q a A).natDegree_eq.le

/-- The normalized monic squared-weight block is a common scalar multiple
of the minimal partner raw weight. -/
theorem restartFourPhase_squaredWeightMap_eq_scaled_partnerRawWeight
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hA : A = canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a A)) :
    generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A) =
      fun i ↦
        (restartFourPhaseCoefficientNormalizer d q a A /
          canonicalMonicEnergy 4 (restartFourCoreRoot d q)
            (restartFourPhaseCoefficientWeight d q a A)) *
          restartFourPhasePartnerRawWeight d q a A i := by
  funext i
  simp only [generalMonicSquaredWeightMap,
    restartFourPhaseCoefficientWeight,
    restartFourPhasePartnerRawWeight]
  rw [← hA]
  ring

/-- Therefore the canonical polynomial produced by the actual normalized
squared-weight block is exactly the intrinsic partner polynomial. -/
theorem restartFourPhase_nextCanonicalPolynomial_eq_partnerPolynomial
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hA : A = canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a A))
    (hscale :
      restartFourPhaseCoefficientNormalizer d q a A /
        canonicalMonicEnergy 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientWeight d q a A) ≠ 0)
    (hdetRaw :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q a A)).det ≠ 0)
    (hdetNext :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientWeight d q a A))).det ≠ 0) :
    canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
        (generalMonicSquaredWeightMap 4 (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientWeight d q a A)) =
      restartFourPhasePartnerPolynomial d q a A := by
  let c := restartFourPhaseCoefficientNormalizer d q a A /
    canonicalMonicEnergy 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q a A)
  have hmap := restartFourPhase_squaredWeightMap_eq_scaled_partnerRawWeight hA
  have hdetScaled :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (fun i ↦ c * restartFourPhasePartnerRawWeight d q a A i)).det ≠ 0 := by
    rw [← hmap]
    exact hdetNext
  rw [hmap]
  exact canonicalMonicPolynomial_commonScale
    (by simpa only [c] using hscale) hdetRaw hdetScaled

end

end ProofProject
