module

public import ProofProject.RestartFourPhaseRecoveredInverse
public import ProofProject.RestartFourAffineFixedPoint

@[expose] public section


/-!
# Exact reconstruction from the recovered restart-four coordinates

The finite-sum recovered polynomial and root give an exact inverse to
affine nodal identity on the regular mass-one locus. This strengthens the local
inverse-function argument in the source: no Jacobian computation is needed
for the coefficient-to-weight chart.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- A regular mass-one weight is pointwise the recovered scale times the
raw coefficient weight. -/
theorem restartFour_recoveredScale_mul_phaseRawWeight
    {d : RestartFourAlgebraicData} {q : ℝ} {w : Fin 6 → ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (i : Fin 6) :
    degreeFourRecoveredScale (restartFourCoreRoot d q) w *
        restartFourPhaseCoefficientRawWeight d q
          (degreeFourRecoveredRoot (restartFourCoreRoot d q) w)
          (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w) i =
      w i := by
  let lam := restartFourCoreRoot d q
  let A := degreeFourRecoveredPolynomial lam w
  let scale := degreeFourRecoveredScale lam w
  let a := degreeFourRecoveredRoot lam w
  let dv := (restartFourDelta d q).derivative.eval (lam i)
  have hdv : dv ≠ 0 := by
    simpa [dv, lam] using restartFourDelta_derivative_coreRoot_ne_zero hcore i
  have hav : A.eval (lam i) ≠ 0 := by
    simpa [A, lam] using hAeval i
  have hnodal : sixNodeNodalWeight lam i = dv⁻¹ := by
    simpa [sixNodeNodalWeight, restartFourDelta, Lagrange.nodal, lam, dv] using
      (Lagrange.nodalWeight_eq_eval_derivative_nodal
        (s := (Finset.univ : Finset (Fin 6)))
        (v := lam) (Finset.mem_univ i))
  have hroot := degreeFourRecovered_root_identity
    hcore hdet hscale i
  change w i * A.eval (lam i) =
      sixNodeNodalWeight lam i * scale * (lam i - a) at hroot
  rw [hnodal] at hroot
  change scale * ((lam i - a) / (A.eval (lam i) * dv)) = w i
  field_simp [hav, hdv] at hroot ⊢
  nlinarith

/-- The normalizer recovered from a regular mass-one weight is its
fourth recovered moment. -/
theorem restartFour_recovered_phaseNormalizer_eq_scale
    {d : RestartFourAlgebraicData} {q : ℝ} {w : Fin 6 → ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1) :
    restartFourPhaseCoefficientNormalizer d q
        (degreeFourRecoveredRoot (restartFourCoreRoot d q) w)
        (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w) =
      degreeFourRecoveredScale (restartFourCoreRoot d q) w := by
  let scale := degreeFourRecoveredScale (restartFourCoreRoot d q) w
  let a := degreeFourRecoveredRoot (restartFourCoreRoot d q) w
  let A := degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w
  have hpoint (i : Fin 6) :
      scale * restartFourPhaseCoefficientRawWeight d q a A i = w i := by
    simpa only [scale, a, A] using
      restartFour_recoveredScale_mul_phaseRawWeight
        hcore hdet hscale hAeval i
  have hsumRaw :
      scale * (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q a A i) = 1 := by
    rw [Finset.mul_sum]
    simpa only [hpoint] using hsum
  have hsumRawValue :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q a A i) = scale⁻¹ := by
    apply mul_left_cancel₀ (by simpa only [scale] using hscale)
    rw [hsumRaw]
    exact (mul_inv_cancel₀ (by simpa only [scale] using hscale)).symm
  rw [restartFourPhaseCoefficientNormalizer]
  change (∑ i : Fin 6,
    restartFourPhaseCoefficientRawWeight d q a A i)⁻¹ = scale
  rw [hsumRawValue, inv_inv]

/-- Exact right-inverse identity: applying affine nodal identity to the finite-sum
recovered root and polynomial returns the original weight. -/
theorem restartFourPhaseCoefficientWeight_recovered_reconstruct
    {d : RestartFourAlgebraicData} {q : ℝ} {w : Fin 6 → ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1) :
    restartFourPhaseCoefficientWeight d q
        (degreeFourRecoveredRoot (restartFourCoreRoot d q) w)
        (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w) = w := by
  have hnormalizer := restartFour_recovered_phaseNormalizer_eq_scale
    hcore hdet hscale hAeval hsum
  funext i
  rw [restartFourPhaseCoefficientWeight, hnormalizer]
  exact restartFour_recoveredScale_mul_phaseRawWeight
    hcore hdet hscale hAeval i

end

end ProofProject
