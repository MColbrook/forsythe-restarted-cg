module

public import ProofProject.TwoStepRecognition

@[expose] public section


/-!
# Exact restarted-CG trajectories induce the two-step spectral map
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

theorem krylovResidualPolynomial_eval_two (c : Fin 2 → ℝ) (t : ℝ) :
    (krylovResidualPolynomial c).eval t =
      quadraticResidualEval (c 0) (c 1) t := by
  rw [krylovResidualPolynomial_eval]
  simp only [Fin.sum_univ_two]
  unfold quadraticResidualEval
  norm_num
  ring

/-- Signed normalized residuals, expressed in the fixed Hermitian eigenbasis. -/
def spectralResidualTrajectory {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (b : RealVector n) (x : ℕ → RealVector n) :
    ℕ → RealVector n :=
  fun k ↦ spectralCoords hA (normalizedResidual A b (x k))

theorem twoStepTrajectory_isSpectralBlock {n : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b x₀ : RealVector n) (x : ℕ → RealVector n)
    (htraj : IsRestartedCGTrajectory 2 A b x₀ x)
    (hnever : NeverTerminates A b x) (k : ℕ) :
    IsTwoStepSpectralBlock hA.isHermitian.eigenvalues
      (spectralResidualTrajectory hA.isHermitian b x k)
      (spectralResidualTrajectory hA.isHermitian b x (k + 1)) := by
  let r := residual A b (x k)
  let rnext := residual A b (x (k + 1))
  let nr := euclideanNorm r
  let nrnext := euclideanNorm rnext
  let lam := hA.isHermitian.eigenvalues
  let y := spectralResidualTrajectory hA.isHermitian b x k
  let z := spectralResidualTrajectory hA.isHermitian b x (k + 1)
  have hr : r ≠ 0 := by simpa [r] using hnever k
  have hrnext : rnext ≠ 0 := by simpa [rnext] using hnever (k + 1)
  have hnr : 0 < nr := by simpa [nr] using (euclideanNorm_pos_iff r).2 hr
  have hnrnext : 0 < nrnext := by
    simpa [nrnext] using (euclideanNorm_pos_iff rnext).2 hrnext
  have hyunit : ∑ i, y i ^ 2 = 1 := by
    simpa [y, spectralResidualTrajectory] using
      spectralCoords_normalizedResidual_unit hA.isHermitian hr
  have hzunit : ∑ i, z i ^ 2 = 1 := by
    simpa [z, rnext, spectralResidualTrajectory] using
      spectralCoords_normalizedResidual_unit hA.isHermitian hrnext
  have hmin := htraj.2 k (hnever k)
  obtain ⟨c, -, hmom, hout⟩ := minimizer_spectral_block hA b r (x k) (x (k + 1))
    (by rfl) hmin
  have hycoord (i : Fin n) :
      spectralCoords hA.isHermitian r i = nr * y i := by
    have hn := congrFun
      (spectralCoords_normalizedResidual hA.isHermitian b (x k)) i
    change y i = nr⁻¹ * spectralCoords hA.isHermitian r i at hn
    rw [hn]
    field_simp [hnr.ne']
  have hzcoord (i : Fin n) :
      z i = nrnext⁻¹ * spectralCoords hA.isHermitian rnext i := by
    exact congrFun
      (spectralCoords_normalizedResidual hA.isHermitian b (x (k + 1))) i
  have hp₀ :
      ∑ i, y i ^ 2 * quadraticResidualEval (c 0) (c 1) (lam i) = 0 := by
    have hm := hmom (0 : Fin 2)
    simp only [Fin.isValue, pow_zero, mul_one, krylovResidualPolynomial_eval_two] at hm
    have hscaled : nr ^ 2 *
        (∑ i, y i ^ 2 * quadraticResidualEval (c 0) (c 1) (lam i)) = 0 := by
      calc
        nr ^ 2 *
            (∑ i, y i ^ 2 * quadraticResidualEval (c 0) (c 1) (lam i)) =
            ∑ i, spectralCoords hA.isHermitian r i ^ 2 *
              quadraticResidualEval (c 0) (c 1) (lam i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hycoord]
          ring
        _ = 0 := by simpa [lam] using hm
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hnr.ne')
  have hp₁ :
      ∑ i, y i ^ 2 * quadraticResidualEval (c 0) (c 1) (lam i) * lam i = 0 := by
    have hm := hmom (1 : Fin 2)
    simp only [Fin.isValue, pow_one, krylovResidualPolynomial_eval_two] at hm
    have hscaled : nr ^ 2 *
        (∑ i, y i ^ 2 * quadraticResidualEval (c 0) (c 1) (lam i) * lam i) = 0 := by
      calc
        nr ^ 2 *
            (∑ i, y i ^ 2 * quadraticResidualEval (c 0) (c 1) (lam i) * lam i) =
            ∑ i, spectralCoords hA.isHermitian r i ^ 2 *
              quadraticResidualEval (c 0) (c 1) (lam i) * lam i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hycoord]
          ring
        _ = 0 := by simpa [lam] using hm
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hnr.ne')
  apply isTwoStepSpectralBlock_of_orthogonal_quadratic
      (c₀ := c 0) (c₁ := c 1) (scale := nr / nrnext)
  · intro i
    simpa [lam] using hA.eigenvalues_pos i
  · exact hyunit
  · exact hzunit
  · exact div_pos hnr hnrnext
  · intro i
    change z i = (nr / nrnext) *
      quadraticResidualEval (c 0) (c 1) (lam i) * y i
    rw [hzcoord i]
    have houti := hout i
    change spectralCoords hA.isHermitian rnext i =
      (krylovResidualPolynomial c).eval (lam i) *
        spectralCoords hA.isHermitian r i at houti
    rw [houti, hycoord, krylovResidualPolynomial_eval_two]
    field_simp [hnrnext.ne']
  · exact hp₀
  · exact hp₁

end

end ProofProject
