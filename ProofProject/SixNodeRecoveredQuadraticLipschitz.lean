module

public import ProofProject.CompactLipschitz
public import ProofProject.ThreeStepCompletionRegularity
public import ProofProject.SixNodeActualCoordinateDerivative

@[expose] public section


/-!
# Uniform regularity of the recovered six-node quadratic

On a determinant- and energy-regular compact, the two free coefficients of
the explicitly recovered monic quadratic have one Lipschitz constant.  This
turns the summable completion-face pseudo-orbit defect into summable
quadratic-coefficient, evaluation, and ultimately labelled-root defects.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- Uniform Lipschitz control of both recovered-quadratic coefficients on a
regular probability compact, including its simplex boundary. -/
theorem exists_real_lipschitz_bound_sixNodeRecoveredQuadraticCoefficients
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        ∀ v ∈ threeStepWeightRegularCompact lam delta energy,
          dist (sixNodeExplicitRecoveredQuadraticCoefficients lam w)
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v) ≤
            L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightRegularCompact lam hdelta)
  intro w hw
  rw [contDiffAt_pi]
  intro j
  exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
    hlam (threeStepWeightRegularCompact_det_ne hdelta hw)
      (threeStepWeightRegularCompact_energy_ne henergy hw) j).of_le (by simp)

/-- A summable weight-space discrepancy inside one regular compact produces
a summable discrepancy of the two recovered-quadratic coefficient vectors. -/
theorem summable_dist_sixNodeRecoveredQuadraticCoefficients
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w v : ℕ → Fin 6 → ℝ}
    (hw : ∀ n, w n ∈ threeStepWeightRegularCompact lam delta energy)
    (hv : ∀ n, v n ∈ threeStepWeightRegularCompact lam delta energy)
    (hWV : Summable (fun n ↦ dist (w n) (v n))) :
    Summable (fun n ↦
      dist (sixNodeExplicitRecoveredQuadraticCoefficients lam (w n))
        (sixNodeExplicitRecoveredQuadraticCoefficients lam (v n))) := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_sixNodeRecoveredQuadraticCoefficients
      lam hlam hdelta henergy
  exact Summable.of_nonneg_of_le (fun n ↦ dist_nonneg)
    (fun n ↦ hLip (w n) (hw n) (v n) (hv n)) (hWV.mul_left L)

/-- Evaluation of two monic quadratics at the same point is controlled by
the max norm of their two free coefficient vectors. -/
theorem abs_monicQuadratic_eval_sub_le_coefficients_dist
    {K L : Polynomial ℝ} (hK : Polynomial.IsMonicOfDegree K 2)
    (hL : Polynomial.IsMonicOfDegree L 2) (t : ℝ) :
    |K.eval t - L.eval t| ≤
      (|t| + 1) *
        dist (fun j : Fin 2 ↦ K.coeff (j : ℕ))
          (fun j : Fin 2 ↦ L.coeff (j : ℕ)) := by
  let k : Fin 2 → ℝ := fun j ↦ K.coeff (j : ℕ)
  let l : Fin 2 → ℝ := fun j ↦ L.coeff (j : ℕ)
  have hcoeff (j : Fin 2) : |k j - l j| ≤ dist k l := by
    have h := norm_le_pi_norm (k - l) j
    simpa [Real.norm_eq_abs, dist_eq_norm, Pi.sub_apply] using h
  rw [monicQuadratic_eval_eq_coefficients hK,
    monicQuadratic_eval_eq_coefficients hL]
  dsimp [k, l] at hcoeff ⊢
  calc
    |(t ^ 2 + K.coeff 1 * t + K.coeff 0) -
        (t ^ 2 + L.coeff 1 * t + L.coeff 0)| =
        |(K.coeff 1 - L.coeff 1) * t +
          (K.coeff 0 - L.coeff 0)| := by congr 1 <;> ring
    _ ≤ |K.coeff 1 - L.coeff 1| * |t| +
          |K.coeff 0 - L.coeff 0| := by
      simpa [abs_mul] using
        abs_add_le ((K.coeff 1 - L.coeff 1) * t)
          (K.coeff 0 - L.coeff 0)
    _ ≤ dist (fun j : Fin 2 ↦ K.coeff (j : ℕ))
            (fun j : Fin 2 ↦ L.coeff (j : ℕ)) * |t| +
          dist (fun j : Fin 2 ↦ K.coeff (j : ℕ))
            (fun j : Fin 2 ↦ L.coeff (j : ℕ)) := by
      gcongr
      · simpa [k, l] using hcoeff (1 : Fin 2)
      · simpa [k, l] using hcoeff (0 : Fin 2)
    _ = (|t| + 1) *
        dist (fun j : Fin 2 ↦ K.coeff (j : ℕ))
          (fun j : Fin 2 ↦ L.coeff (j : ℕ)) := by ring

/-- Summable coefficient-vector errors give summable residual evaluations
along any uniformly bounded sequence of evaluation points. -/
theorem summable_abs_monicQuadratic_eval_sub_of_coefficients_dist
    {K L : ℕ → Polynomial ℝ} {t : ℕ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (ht : ∀ n, |t n| ≤ R)
    (hK : ∀ n, Polynomial.IsMonicOfDegree (K n) 2)
    (hL : ∀ n, Polynomial.IsMonicOfDegree (L n) 2)
    (hcoeff : Summable (fun n ↦
      dist (fun j : Fin 2 ↦ (K n).coeff (j : ℕ))
        (fun j : Fin 2 ↦ (L n).coeff (j : ℕ)))) :
    Summable (fun n ↦ |(K n).eval (t n) - (L n).eval (t n)|) := by
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
    (hcoeff.mul_left (R + 1))
  calc
    |(K n).eval (t n) - (L n).eval (t n)| ≤
        (|t n| + 1) *
          dist (fun j : Fin 2 ↦ (K n).coeff (j : ℕ))
            (fun j : Fin 2 ↦ (L n).coeff (j : ℕ)) :=
      abs_monicQuadratic_eval_sub_le_coefficients_dist (hK n) (hL n) (t n)
    _ ≤ (R + 1) *
          dist (fun j : Fin 2 ↦ (K n).coeff (j : ℕ))
            (fun j : Fin 2 ↦ (L n).coeff (j : ℕ)) := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      simpa [add_comm] using add_le_add_right (ht n) 1

end

end ProofProject
