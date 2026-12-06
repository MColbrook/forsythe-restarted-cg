module

public import ProofProject.RestartFourCharacteristicCoefficients

@[expose] public section


/-!
# Visibility of the restart-four Hopf mode

The argument is purely algebraic.  If both real and imaginary amplitude
coordinates vanished, the first row would kill both `u` coordinates.  The
normal balance would then identify the two external phase coordinates.  One
external row balance reduces the remaining phase equations to a positive
two-by-two system, after which every coordinate vanishes.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial

theorem restartFourGenericBlockJacobian_visible
    (k p q0 q1 q2 ac0 ac1
      w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12 omega : ℝ)
    (hnormal : ac0 + ac1 = 0)
    (hrow0 :
      (d00 * w00 + d01 * w10 + d02 * w20) +
        (d00 * w01 + d01 * w11 + d02 * w21) = 2)
    (hk : k ≠ 0)
    (hac0 : ac0 ≠ 0)
    (u v : Fin 4 ⊕ Fin 3 → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourGenericBlockJacobian
      k p q0 q1 q2 ac0 ac1 w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12).mulVec u = (-omega) • v)
    (hv : (restartFourGenericBlockJacobian
      k p q0 q1 q2 ac0 ac1 w00 w01 w10 w11 w20 w21
      ell0 ell1 d00 d01 d02 d10 d11 d12).mulVec v = omega • u) :
    u (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 0) ≠ 0 := by
  by_contra hvis
  push_neg at hvis
  rcases hvis with ⟨hua0, hva0⟩
  have hu' := hu
  have hv' := hv
  rw [restartFourGenericBlockJacobian, Matrix.fromBlocks_mulVec] at hu' hv'
  have hua := congrFun hu' (Sum.inl 0)
  have huB0 := congrFun hu' (Sum.inl 1)
  have huB1 := congrFun hu' (Sum.inl 2)
  have huB2 := congrFun hu' (Sum.inl 3)
  have huu := congrFun hu' (Sum.inr 0)
  have hup0 := congrFun hu' (Sum.inr 1)
  have hva := congrFun hv' (Sum.inl 0)
  have hvB0 := congrFun hv' (Sum.inl 1)
  have hvB1 := congrFun hv' (Sum.inl 2)
  have hvB2 := congrFun hv' (Sum.inl 3)
  have hvu := congrFun hv' (Sum.inr 0)
  have hvp0 := congrFun hv' (Sum.inr 1)
  simp [restartFourGenericJ11, restartFourGenericJ12,
    restartFourGenericJ21, restartFourGenericJ22,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hua huB0 huB1 huB2 huu hup0 hva hvB0 hvB1 hvB2 hvu hvp0
  have huu0 : u (Sum.inr 0) = 0 := by
    simp [hva0] at hua
    exact hua.resolve_left hk
  have hvu0 : v (Sum.inr 0) = 0 := by
    simp [hua0] at hva
    exact hva.resolve_left hk
  have hac1 : ac1 = -ac0 := by linarith
  simp [hua0, hva0, huu0, hvu0] at huu hvu hup0 hvp0
  have huphi_eq : u (Sum.inr 1) = u (Sum.inr 2) := by
    rw [hac1] at huu
    have hprod : ac0 * (u (Sum.inr 1) - u (Sum.inr 2)) = 0 := by
      nlinarith [huu]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hac0)
  have hvphi_eq : v (Sum.inr 1) = v (Sum.inr 2) := by
    rw [hac1] at hvu
    have hprod : ac0 * (v (Sum.inr 1) - v (Sum.inr 2)) = 0 := by
      nlinarith [hvu]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hac0)
  simp [hua0, hva0] at huB0 huB1 huB2 hvB0 hvB1 hvB2
  rw [← huphi_eq] at huB0 huB1 huB2
  rw [← hvphi_eq] at hvB0 hvB1 hvB2
  have hweighted_u :
      d00 * u (Sum.inl 1) + d01 * u (Sum.inl 2) + d02 * u (Sum.inl 3) +
          ((d00 * w00 + d01 * w10 + d02 * w20) +
            (d00 * w01 + d01 * w11 + d02 * w21)) * u (Sum.inr 1) =
        -omega *
          (d00 * v (Sum.inl 1) + d01 * v (Sum.inl 2) +
            d02 * v (Sum.inl 3)) := by
    linear_combination d00 * huB0 + d01 * huB1 + d02 * huB2
  have hweighted_v :
      d00 * v (Sum.inl 1) + d01 * v (Sum.inl 2) + d02 * v (Sum.inl 3) +
          ((d00 * w00 + d01 * w10 + d02 * w20) +
            (d00 * w01 + d01 * w11 + d02 * w21)) * v (Sum.inr 1) =
        omega *
          (d00 * u (Sum.inl 1) + d01 * u (Sum.inl 2) +
            d02 * u (Sum.inl 3)) := by
    linear_combination d00 * hvB0 + d01 * hvB1 + d02 * hvB2
  have hphase_u :
      (omega ^ 2 + 2) * u (Sum.inr 1) - omega * v (Sum.inr 1) = 0 := by
    linear_combination hweighted_u - hup0 - omega * hvp0 -
      u (Sum.inr 1) * hrow0
  have hphase_v :
      omega * u (Sum.inr 1) + (omega ^ 2 + 2) * v (Sum.inr 1) = 0 := by
    linear_combination hweighted_v - hvp0 + omega * hup0 -
      v (Sum.inr 1) * hrow0
  have hdet_pos : 0 < (omega ^ 2 + 2) ^ 2 + omega ^ 2 := by positivity
  have huphi_product :
      ((omega ^ 2 + 2) ^ 2 + omega ^ 2) * u (Sum.inr 1) = 0 := by
    linear_combination (omega ^ 2 + 2) * hphase_u + omega * hphase_v
  have huphi0 : u (Sum.inr 1) = 0 :=
    (mul_eq_zero.mp huphi_product).resolve_left (ne_of_gt hdet_pos)
  have hvphi0 : v (Sum.inr 1) = 0 := by
    rw [huphi0] at hphase_v
    simp only [mul_zero, zero_add] at hphase_v
    exact (mul_eq_zero.mp hphase_v).resolve_left (by positivity)
  have huphi1 : u (Sum.inr 2) = 0 := huphi_eq.symm.trans huphi0
  have hvphi1 : v (Sum.inr 2) = 0 := hvphi_eq.symm.trans hvphi0
  simp [hua0, hva0, huphi0, huphi1, hvphi0, hvphi1] at huB0 huB1 huB2 hvB0 hvB1 hvB2
  have hunit_pos : 0 < 1 + omega ^ 2 := by positivity
  have huB0_product : (1 + omega ^ 2) * u (Sum.inl 1) = 0 := by
    linear_combination huB0 - omega * hvB0
  have huB0_zero : u (Sum.inl 1) = 0 :=
    (mul_eq_zero.mp huB0_product).resolve_left (ne_of_gt hunit_pos)
  have hvB0_zero : v (Sum.inl 1) = 0 := by
    rw [huB0_zero] at hvB0
    simpa using hvB0
  have huB1_product : (1 + omega ^ 2) * u (Sum.inl 2) = 0 := by
    linear_combination huB1 - omega * hvB1
  have huB1_zero : u (Sum.inl 2) = 0 :=
    (mul_eq_zero.mp huB1_product).resolve_left (ne_of_gt hunit_pos)
  have hvB1_zero : v (Sum.inl 2) = 0 := by
    rw [huB1_zero] at hvB1
    simpa using hvB1
  have huB2_product : (1 + omega ^ 2) * u (Sum.inl 3) = 0 := by
    linear_combination huB2 - omega * hvB2
  have huB2_zero : u (Sum.inl 3) = 0 :=
    (mul_eq_zero.mp huB2_product).resolve_left (ne_of_gt hunit_pos)
  have hvB2_zero : v (Sum.inl 3) = 0 := by
    rw [huB2_zero] at hvB2
    simpa using hvB2
  have hu_zero : u = 0 := by
    funext i
    rcases i with i | i
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  have hv_zero : v = 0 := by
    funext i
    rcases i with i | i
    · fin_cases i <;> assumption
    · fin_cases i <;> assumption
  exact hnonzero.elim (fun h ↦ h hu_zero) (fun h ↦ h hv_zero)

theorem restartFourBlockJacobian_visible_of_critical
    (d : RestartFourAlgebraicData) (q omega : ℝ)
    (hcrit : RestartFourCriticalEquations
      d q (d.alpha q) (d.amplitude q))
    (hk : restartFourKappa d q (d.alpha q) ≠ 0)
    (hac0 : restartFourJacobianWeightedNormal d q 0 ≠ 0)
    (u v : Fin 4 ⊕ Fin 3 → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourBlockJacobian d q).mulVec u = (-omega) • v)
    (hv : (restartFourBlockJacobian d q).mulVec v = omega • u) :
    u (Sum.inl 0) ≠ 0 ∨ v (Sum.inl 0) ≠ 0 := by
  have hrow := restartFourGeneric_tangent_row_balance hcrit 0
  have hrow' :
      (restartFourJacobianDComponent d q 0 0 *
            restartFourJacobianWeightedTangent d q 0 0 +
          restartFourJacobianDComponent d q 0 1 *
            restartFourJacobianWeightedTangent d q 1 0 +
          restartFourJacobianDComponent d q 0 2 *
            restartFourJacobianWeightedTangent d q 2 0) +
        (restartFourJacobianDComponent d q 0 0 *
            restartFourJacobianWeightedTangent d q 0 1 +
          restartFourJacobianDComponent d q 0 1 *
            restartFourJacobianWeightedTangent d q 1 1 +
          restartFourJacobianDComponent d q 0 2 *
            restartFourJacobianWeightedTangent d q 2 1) = 2 := by
    simp [Fin.sum_univ_succ] at hrow
    linarith
  unfold restartFourBlockJacobian at hu hv
  exact restartFourGenericBlockJacobian_visible
    (restartFourKappa d q (d.alpha q))
    (restartFourPLinear d q)
    (restartFourJacobianQComponent d q 0)
    (restartFourJacobianQComponent d q 1)
    (restartFourJacobianQComponent d q 2)
    (restartFourJacobianWeightedNormal d q 0)
    (restartFourJacobianWeightedNormal d q 1)
    (restartFourJacobianWeightedTangent d q 0 0)
    (restartFourJacobianWeightedTangent d q 0 1)
    (restartFourJacobianWeightedTangent d q 1 0)
    (restartFourJacobianWeightedTangent d q 1 1)
    (restartFourJacobianWeightedTangent d q 2 0)
    (restartFourJacobianWeightedTangent d q 2 1)
    (restartFourEll d q (d.alpha q) 0)
    (restartFourEll d q (d.alpha q) 1)
    (restartFourJacobianDComponent d q 0 0)
    (restartFourJacobianDComponent d q 0 1)
    (restartFourJacobianDComponent d q 0 2)
    (restartFourJacobianDComponent d q 1 0)
    (restartFourJacobianDComponent d q 1 1)
    (restartFourJacobianDComponent d q 1 2)
    omega
    (restartFourGeneric_normal_balance hcrit) hrow' hk hac0
    u v hnonzero hu hv

theorem restartFourScalarJacobian_visible_of_critical
    (d : RestartFourAlgebraicData) (q omega : ℝ)
    (hcrit : RestartFourCriticalEquations
      d q (d.alpha q) (d.amplitude q))
    (hk : restartFourKappa d q (d.alpha q) ≠ 0)
    (hac0 : restartFourJacobianWeightedNormal d q 0 ≠ 0)
    (u v : Fin 7 → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : (restartFourScalarJacobian d q).mulVec u = (-omega) • v)
    (hv : (restartFourScalarJacobian d q).mulVec v = omega • u) :
    u 0 ≠ 0 ∨ v 0 ≠ 0 := by
  let ub : Fin 4 ⊕ Fin 3 → ℝ := u ∘ restartFourScalarBlockEquiv.symm
  let vb : Fin 4 ⊕ Fin 3 → ℝ := v ∘ restartFourScalarBlockEquiv.symm
  have hub_nonzero : ub ≠ 0 ∨ vb ≠ 0 := by
    rcases hnonzero with hu0 | hv0
    · left
      intro hub0
      apply hu0
      funext i
      have hi := congrFun hub0 (restartFourScalarBlockEquiv i)
      simpa [ub] using hi
    · right
      intro hvb0
      apply hv0
      funext i
      have hi := congrFun hvb0 (restartFourScalarBlockEquiv i)
      simpa [vb] using hi
  have hub : (restartFourBlockJacobian d q).mulVec ub = (-omega) • vb := by
    rw [← restartFourScalarJacobian_reindex d q, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv]
    have hub_comp :
        ub ∘ restartFourScalarBlockEquiv.symm.symm = u := by
      funext i
      simp [ub]
    rw [hub_comp, hu]
    rfl
  have hvb : (restartFourBlockJacobian d q).mulVec vb = omega • ub := by
    rw [← restartFourScalarJacobian_reindex d q, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv]
    have hvb_comp :
        vb ∘ restartFourScalarBlockEquiv.symm.symm = v := by
      funext i
      simp [vb]
    rw [hvb_comp, hv]
    rfl
  have hvis := restartFourBlockJacobian_visible_of_critical
    d q omega hcrit hk hac0 ub vb hub_nonzero hub hvb
  simpa [ub, vb, restartFourScalarBlockEquiv,
    restartFourBlockToScalarIndex] using hvis

lemma restartFourMinusCoreRootBranch_ne_alpha
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (i : Fin 6) :
    restartFourMinusRootBranch q (restartFourCoreIndex i) ≠ a := by
  have hi := (restartFourMinusRootBranch_spec hq
    (restartFourCoreIndex i)).1
  have haPos : 0 < a := by
    norm_num [restartFourAlphaInterval] at ha
    linarith
  have haHalf : a < 1 / 2 := by
    norm_num [restartFourAlphaInterval] at ha
    linarith
  fin_cases i
  · have hroot := hi.2
    change restartFourMinusRootBranch q 0 <
      (-1023335837365707 / 268435456000000 : ℝ) at hroot
    have : restartFourMinusRootBranch q 0 < 0 := hroot.trans (by norm_num)
    exact ne_of_lt (this.trans haPos)
  · have hroot := hi.2
    change restartFourMinusRootBranch q 1 <
      (-1250789296801233 / 536870912000000 : ℝ) at hroot
    have : restartFourMinusRootBranch q 1 < 0 := hroot.trans (by norm_num)
    exact ne_of_lt (this.trans haPos)
  · have hroot := hi.2
    change restartFourMinusRootBranch q 3 <
      (-1457962811952159 / 4294967296000000 : ℝ) at hroot
    have : restartFourMinusRootBranch q 3 < 0 := hroot.trans (by norm_num)
    exact ne_of_lt (this.trans haPos)
  · have hroot := hi.1
    change (45058325692297 / 67108864000000 : ℝ) <
      restartFourMinusRootBranch q 4 at hroot
    have hhalf : (1 / 2 : ℝ) <
        45058325692297 / 67108864000000 := by norm_num
    have : (1 / 2 : ℝ) < restartFourMinusRootBranch q 4 :=
      hhalf.trans hroot
    exact ne_of_gt (haHalf.trans this)
  · have hroot := hi.1
    change (2351815971925777 / 1073741824000000 : ℝ) <
      restartFourMinusRootBranch q 6 at hroot
    have hhalf : (1 / 2 : ℝ) <
        2351815971925777 / 1073741824000000 := by norm_num
    have : (1 / 2 : ℝ) < restartFourMinusRootBranch q 6 :=
      hhalf.trans hroot
    exact ne_of_gt (haHalf.trans this)
  · have hroot := hi.1
    change (297105496968041927 / 68719476736000000 : ℝ) <
      restartFourMinusRootBranch q 7 at hroot
    have hhalf : (1 / 2 : ℝ) <
        297105496968041927 / 68719476736000000 := by norm_num
    have : (1 / 2 : ℝ) < restartFourMinusRootBranch q 7 :=
      hhalf.trans hroot
    exact ne_of_gt (haHalf.trans this)

theorem restartFourDataOf_kappa_ne_zero_on_alpha
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (tangent : ℝ → ℝ → Fin 2 → Fin 3 → ℝ)
    (qStar omegaStar : ℝ) {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourKappa
        (restartFourDataOf alpha amplitude tangent qStar omegaStar) q a ≠ 0 := by
  let d := restartFourDataOf alpha amplitude tangent qStar omegaStar
  have hdelta : (restartFourDelta d q).eval a ≠ 0 := by
    rw [restartFourDelta, eval_prod, Finset.prod_ne_zero_iff]
    intro i _hi
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr
      (restartFourMinusCoreRootBranch_ne_alpha hq ha i).symm
  unfold restartFourKappa
  exact div_ne_zero (mul_ne_zero (by norm_num) hdelta)
    (by norm_num [restartFourC])

end

end ProofProject
