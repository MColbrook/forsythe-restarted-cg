module

public import ProofProject.RestartFourCharacteristicBridge

@[expose] public section


/-!
# Coefficients in the restart-four characteristic polynomial

This module identifies the entries occurring in the generic Schur-complement
calculation with the scalar coefficients in the trusted restart-four
characteristic polynomial.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial

lemma restartFourDApply_eq_sum_components
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2) (B : Fin 3 → ℝ) :
    restartFourDApply d q h B =
      ∑ j : Fin 3, restartFourJacobianDComponent d q h j * B j := by
  simp [restartFourDApply, restartFourJacobianDComponent, Fin.sum_univ_succ]
  ring

lemma restartFourTangentRate_eq_sum_components
    (d : RestartFourAlgebraicData) (q a : ℝ) (h g : Fin 2) :
    restartFourTangentRate d q a h g =
      ∑ j : Fin 3,
        restartFourJacobianDComponent d q h j * d.tangent q a g j := by
  exact restartFourDApply_eq_sum_components d q h (d.tangent q a g)

lemma deriv_restartFourTangentRate_eq_sum_components
    (d : RestartFourAlgebraicData) (q a : ℝ) (h g : Fin 2)
    (hdiff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun x ↦ d.tangent q x g j) a) :
    deriv (fun x ↦ restartFourTangentRate d q x h g) a =
      ∑ j : Fin 3, restartFourJacobianDComponent d q h j *
        deriv (fun x ↦ d.tangent q x g j) a := by
  have hfun :
      (fun x ↦ restartFourTangentRate d q x h g) =
        fun x ↦ ∑ j : Fin 3,
          restartFourJacobianDComponent d q h j * d.tangent q x g j := by
    funext x
    exact restartFourTangentRate_eq_sum_components d q x h g
  rw [hfun]
  exact (HasDerivAt.sum fun j (_hj : j ∈ Finset.univ) ↦
    (hdiff j).hasDerivAt.const_mul
      (restartFourJacobianDComponent d q h j)).deriv

theorem restartFourGLinear_eq_D_mul_q
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2)
    (hdiff : ∀ g : Fin 2, ∀ j : Fin 3,
      DifferentiableAt ℝ (fun x ↦ d.tangent q x g j) (d.alpha q)) :
    restartFourGLinear d q h =
      ∑ j : Fin 3, restartFourJacobianDComponent d q h j *
        restartFourJacobianQComponent d q j := by
  unfold restartFourGLinear
  calc
    (∑ g : Fin 2, d.amplitude q g *
        deriv (fun a ↦ restartFourTangentRate d q a h g) (d.alpha q)) =
        ∑ g : Fin 2, d.amplitude q g *
          (∑ j : Fin 3, restartFourJacobianDComponent d q h j *
            deriv (fun x ↦ d.tangent q x g j) (d.alpha q)) := by
      apply Finset.sum_congr rfl
      intro g _hg
      rw [deriv_restartFourTangentRate_eq_sum_components
        d q (d.alpha q) h g (hdiff g)]
    _ = ∑ j : Fin 3, restartFourJacobianDComponent d q h j *
          restartFourJacobianQComponent d q j := by
      unfold restartFourJacobianQComponent
      simp [Fin.sum_univ_succ]
      ring

lemma restartFourD_mul_weightedTangent
    (d : RestartFourAlgebraicData) (q : ℝ) (h g : Fin 2) :
    (∑ j : Fin 3,
      restartFourJacobianDComponent d q h j *
        restartFourJacobianWeightedTangent d q j g) =
      d.amplitude q g *
        restartFourTangentRate d q (d.alpha q) h g := by
  rw [restartFourTangentRate_eq_sum_components]
  simp [restartFourJacobianWeightedTangent, Fin.sum_univ_succ]
  ring

lemma restartFourGeneric_normal_balance
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hcrit : RestartFourCriticalEquations
      d q (d.alpha q) (d.amplitude q)) :
    restartFourJacobianWeightedNormal d q 0 +
        restartFourJacobianWeightedNormal d q 1 = 0 := by
  simpa [restartFourJacobianWeightedNormal, Fin.sum_univ_succ] using hcrit.1

lemma restartFourGeneric_tangent_row_balance
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hcrit : RestartFourCriticalEquations
      d q (d.alpha q) (d.amplitude q)) (h : Fin 2) :
    (∑ j : Fin 3,
      restartFourJacobianDComponent d q h j *
        restartFourJacobianWeightedTangent d q j 0) +
      (∑ j : Fin 3,
        restartFourJacobianDComponent d q h j *
          restartFourJacobianWeightedTangent d q j 1) = 2 := by
  rw [restartFourD_mul_weightedTangent, restartFourD_mul_weightedTangent]
  simpa [Fin.sum_univ_succ, add_comm] using hcrit.2 h

theorem restartFourGenericExpectedCharpoly_eq_expected
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hdiff : ∀ g : Fin 2, ∀ j : Fin 3,
      DifferentiableAt ℝ (fun x ↦ d.tangent q x g j) (d.alpha q)) :
    restartFourGenericExpectedCharpoly
        (restartFourKappa d q (d.alpha q))
        (restartFourPLinear d q)
        (restartFourJacobianWeightedNormal d q 0)
        (restartFourEll d q (d.alpha q) 0)
        (restartFourEll d q (d.alpha q) 1)
        (restartFourJacobianQComponent d q 0)
        (restartFourJacobianQComponent d q 1)
        (restartFourJacobianQComponent d q 2)
        (restartFourJacobianDComponent d q 0 0)
        (restartFourJacobianDComponent d q 0 1)
        (restartFourJacobianDComponent d q 0 2)
        (restartFourJacobianDComponent d q 1 0)
        (restartFourJacobianDComponent d q 1 1)
        (restartFourJacobianDComponent d q 1 2)
        (restartFourJacobianWeightedTangent d q 0 0)
        (restartFourJacobianWeightedTangent d q 0 1)
        (restartFourJacobianWeightedTangent d q 1 0)
        (restartFourJacobianWeightedTangent d q 1 1)
        (restartFourJacobianWeightedTangent d q 2 0)
        (restartFourJacobianWeightedTangent d q 2 1) =
      restartFourExpectedCharpoly d q := by
  have hg0 := restartFourGLinear_eq_D_mul_q d q 0 hdiff
  have hg1 := restartFourGLinear_eq_D_mul_q d q 1 hdiff
  have ht01 := restartFourD_mul_weightedTangent d q 0 1
  have ht10 := restartFourD_mul_weightedTangent d q 1 0
  have hg0' :
      restartFourJacobianDComponent d q 0 0 *
          restartFourJacobianQComponent d q 0 +
        restartFourJacobianDComponent d q 0 1 *
          restartFourJacobianQComponent d q 1 +
        restartFourJacobianDComponent d q 0 2 *
          restartFourJacobianQComponent d q 2 =
        restartFourGLinear d q 0 := by
    rw [hg0]
    simp [Fin.sum_univ_succ]
    ring
  have hg1' :
      restartFourJacobianDComponent d q 1 0 *
          restartFourJacobianQComponent d q 0 +
        restartFourJacobianDComponent d q 1 1 *
          restartFourJacobianQComponent d q 1 +
        restartFourJacobianDComponent d q 1 2 *
          restartFourJacobianQComponent d q 2 =
        restartFourGLinear d q 1 := by
    rw [hg1]
    simp [Fin.sum_univ_succ]
    ring
  have ht01' :
      restartFourJacobianDComponent d q 0 0 *
          restartFourJacobianWeightedTangent d q 0 1 +
        restartFourJacobianDComponent d q 0 1 *
          restartFourJacobianWeightedTangent d q 1 1 +
        restartFourJacobianDComponent d q 0 2 *
          restartFourJacobianWeightedTangent d q 2 1 =
        d.amplitude q 1 *
          restartFourTangentRate d q (d.alpha q) 0 1 := by
    rw [← ht01]
    simp [Fin.sum_univ_succ]
    ring
  have ht10' :
      restartFourJacobianDComponent d q 1 0 *
          restartFourJacobianWeightedTangent d q 0 0 +
        restartFourJacobianDComponent d q 1 1 *
          restartFourJacobianWeightedTangent d q 1 0 +
        restartFourJacobianDComponent d q 1 2 *
          restartFourJacobianWeightedTangent d q 2 0 =
        d.amplitude q 0 *
          restartFourTangentRate d q (d.alpha q) 1 0 := by
    rw [← ht10]
    simp [Fin.sum_univ_succ]
    ring
  have htau :
      restartFourKappa d q (d.alpha q) * restartFourPLinear d q +
          restartFourJacobianWeightedNormal d q 0 *
            (restartFourEll d q (d.alpha q) 0 -
              restartFourEll d q (d.alpha q) 1) +
          (2 -
            ((restartFourJacobianDComponent d q 0 0 *
                  restartFourJacobianWeightedTangent d q 0 1 +
                restartFourJacobianDComponent d q 0 1 *
                  restartFourJacobianWeightedTangent d q 1 1 +
                restartFourJacobianDComponent d q 0 2 *
                  restartFourJacobianWeightedTangent d q 2 1) +
              (restartFourJacobianDComponent d q 1 0 *
                  restartFourJacobianWeightedTangent d q 0 0 +
                restartFourJacobianDComponent d q 1 1 *
                  restartFourJacobianWeightedTangent d q 1 0 +
                restartFourJacobianDComponent d q 1 2 *
                  restartFourJacobianWeightedTangent d q 2 0))) =
        restartFourThetaTrace d q := by
    rw [ht01', ht10']
    rfl
  have hkth :
      restartFourKappa d q (d.alpha q) *
          ((2 -
              ((restartFourJacobianDComponent d q 0 0 *
                    restartFourJacobianWeightedTangent d q 0 1 +
                  restartFourJacobianDComponent d q 0 1 *
                    restartFourJacobianWeightedTangent d q 1 1 +
                  restartFourJacobianDComponent d q 0 2 *
                    restartFourJacobianWeightedTangent d q 2 1) +
                (restartFourJacobianDComponent d q 1 0 *
                    restartFourJacobianWeightedTangent d q 0 0 +
                  restartFourJacobianDComponent d q 1 1 *
                    restartFourJacobianWeightedTangent d q 1 0 +
                  restartFourJacobianDComponent d q 1 2 *
                    restartFourJacobianWeightedTangent d q 2 0))) *
                restartFourPLinear d q -
            restartFourJacobianWeightedNormal d q 0 *
              ((restartFourJacobianDComponent d q 0 0 *
                    restartFourJacobianQComponent d q 0 +
                  restartFourJacobianDComponent d q 0 1 *
                    restartFourJacobianQComponent d q 1 +
                  restartFourJacobianDComponent d q 0 2 *
                    restartFourJacobianQComponent d q 2) -
                (restartFourJacobianDComponent d q 1 0 *
                    restartFourJacobianQComponent d q 0 +
                  restartFourJacobianDComponent d q 1 1 *
                    restartFourJacobianQComponent d q 1 +
                  restartFourJacobianDComponent d q 1 2 *
                    restartFourJacobianQComponent d q 2))) =
        restartFourThetaConstant d q := by
    rw [ht01', ht10', hg0', hg1']
    rfl
  unfold restartFourGenericExpectedCharpoly restartFourExpectedCharpoly
  dsimp only
  rw [htau, hkth]

theorem restartFourScalarJacobian_charpoly_eq_expected
    (d : RestartFourAlgebraicData) (q : ℝ)
    (hcrit : RestartFourCriticalEquations
      d q (d.alpha q) (d.amplitude q))
    (hdiff : ∀ g : Fin 2, ∀ j : Fin 3,
      DifferentiableAt ℝ (fun x ↦ d.tangent q x g j) (d.alpha q)) :
    (restartFourScalarJacobian d q).charpoly =
      restartFourExpectedCharpoly d q := by
  rw [← restartFourBlockJacobian_charpoly_eq_scalar d q]
  unfold restartFourBlockJacobian
  rw [restartFourGenericBlockJacobian_charpoly]
  · exact restartFourGenericExpectedCharpoly_eq_expected d q hdiff
  · exact restartFourGeneric_normal_balance hcrit
  · have hb := restartFourGeneric_tangent_row_balance hcrit 0
    simp [Fin.sum_univ_succ] at hb ⊢
    linarith
  · have hb := restartFourGeneric_tangent_row_balance hcrit 1
    simp [Fin.sum_univ_succ] at hb ⊢
    linarith

end

end ProofProject
