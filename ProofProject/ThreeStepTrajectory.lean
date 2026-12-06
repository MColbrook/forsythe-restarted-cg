module

public import ProofProject.ThreeStepRegularity
public import ProofProject.TwoStepTrajectory

@[expose] public section


/-!
# Exact restart-three trajectories and cubic spectral blocks

This file transfers one exact CG/Galerkin block to the cubic recognition
interface.  The displayed active-node subsystem is kept explicit; it is the
regularity input used by `GeneralMomentGramInverse` and by the Cramer sign
argument in `ThreeStepRecognition`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- A nonterminating exact restart-three step, together with three distinct
active spectral nodes, is exactly the negatively signed normalized cubic
spectral update. -/
theorem threeStepTrajectory_isSpectralBlock_of_active_subsystem
    {n : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b x₀ : RealVector n) (x : ℕ → RealVector n)
    (htraj : IsRestartedCGTrajectory 3 A b x₀ x)
    (hnever : NeverTerminates A b x) (k : ℕ)
    (node : Fin 3 → Fin n)
    (hnodes : Function.Injective
      (hA.isHermitian.eigenvalues ∘ node))
    (hnodeActive : ∀ j,
      spectralResidualTrajectory hA.isHermitian b x k (node j) ≠ 0) :
    IsThreeStepSpectralBlock hA.isHermitian.eigenvalues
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
  obtain ⟨c, -, hmom, hout⟩ :=
    minimizer_spectral_block hA b r (x k) (x (k + 1)) (by rfl) hmin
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
  have horth : ∀ j : Fin 3,
      ∑ i, y i ^ 2 * cubicResidualEval c (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    have hm := hmom j
    simp only [krylovResidualPolynomial_eval_three] at hm
    have hscaled : nr ^ 2 *
        (∑ i, y i ^ 2 * cubicResidualEval c (lam i) *
          lam i ^ (j : ℕ)) = 0 := by
      calc
        nr ^ 2 *
            (∑ i, y i ^ 2 * cubicResidualEval c (lam i) *
              lam i ^ (j : ℕ)) =
            ∑ i, spectralCoords hA.isHermitian r i ^ 2 *
              cubicResidualEval c (lam i) * lam i ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hycoord]
          ring
        _ = 0 := by simpa [lam] using hm
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hnr.ne')
  apply isThreeStepSpectralBlock_of_orthogonal_cubic
      (c := c) (scale := nr / nrnext) node
  · intro i
    simpa [lam] using hA.eigenvalues_pos i
  · simpa [lam] using hnodes
  · intro j
    simpa [y] using hnodeActive j
  · exact hyunit
  · exact hzunit
  · exact div_pos hnr hnrnext
  · intro i
    change z i = (nr / nrnext) * cubicResidualEval c (lam i) * y i
    rw [hzcoord i]
    have houti := hout i
    change spectralCoords hA.isHermitian rnext i =
      (krylovResidualPolynomial c).eval (lam i) *
        spectralCoords hA.isHermitian r i at houti
    rw [houti, hycoord, krylovResidualPolynomial_eval_three]
    field_simp [hnrnext.ne']
  · exact horth

/-- Every nonterminating exact restart-three trajectory induces the canonical
negative cubic spectral block.  Regularity is automatic: a hypothetical
quadratic null polynomial would reduce the cubic to a degree-at-most-two
remainder and contradict Galerkin orthogonality and nonzero next residual. -/
theorem threeStepTrajectory_isSpectralBlock {n : ℕ} {A : RealMatrix n}
    (hA : A.PosDef) (b x₀ : RealVector n) (x : ℕ → RealVector n)
    (htraj : IsRestartedCGTrajectory 3 A b x₀ x)
    (hnever : NeverTerminates A b x) (k : ℕ) :
    IsThreeStepSpectralBlock hA.isHermitian.eigenvalues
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
  obtain ⟨c, -, hmom, hout⟩ :=
    minimizer_spectral_block hA b r (x k) (x (k + 1)) (by rfl) hmin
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
  have horth : ∀ j : Fin 3,
      ∑ i, y i ^ 2 * cubicResidualEval c (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    have hm := hmom j
    simp only [krylovResidualPolynomial_eval_three] at hm
    have hscaled : nr ^ 2 *
        (∑ i, y i ^ 2 * cubicResidualEval c (lam i) *
          lam i ^ (j : ℕ)) = 0 := by
      calc
        nr ^ 2 *
            (∑ i, y i ^ 2 * cubicResidualEval c (lam i) *
              lam i ^ (j : ℕ)) =
            ∑ i, spectralCoords hA.isHermitian r i ^ 2 *
              cubicResidualEval c (lam i) * lam i ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hycoord]
          ring
        _ = 0 := by simpa [lam] using hm
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero 2 hnr.ne')
  apply isThreeStepSpectralBlock_of_orthogonal_cubic_auto
      (c := c) (scale := nr / nrnext)
  · intro i
    simpa [lam] using hA.eigenvalues_pos i
  · exact hyunit
  · exact hzunit
  · exact div_pos hnr hnrnext
  · intro i
    change z i = (nr / nrnext) * cubicResidualEval c (lam i) * y i
    rw [hzcoord i]
    have houti := hout i
    change spectralCoords hA.isHermitian rnext i =
      (krylovResidualPolynomial c).eval (lam i) *
        spectralCoords hA.isHermitian r i at houti
    rw [houti, hycoord, krylovResidualPolynomial_eval_three]
    field_simp [hnrnext.ne']
  · exact horth

end

end ProofProject
