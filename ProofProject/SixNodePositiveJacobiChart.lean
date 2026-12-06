module

public import ProofProject.SixNodeExternalMovingRootEndpointSigns
public import ProofProject.SixNodeCompletionClusterFixedPairRegularity
public import ProofProject.SixNodeSignedEndpointReconstructedReturn

@[expose] public section


/-!
# Positive six-node Jacobi coordinates

This module constructs the affine Jacobi coordinates needed by
the response calculation directly from the canonical six-node moment
data. The finite second-kind transform is included only as a bridge between
the explicit recovered quadratic and the last two three-term recurrence
coefficients.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Polynomial

set_option maxHeartbeats 5000000

/-! ## The six-node finite second-kind transform -/

private def sixNodeStieltjesNumerator
    (lam w : Fin 6 → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ lam fun i ↦
    w i / sixNodeNodalWeight lam i

private def sixNodeResidualNumerator
    (lam w : Fin 6 → ℝ) (P : ℝ[X]) : ℝ[X] :=
  Lagrange.interpolate Finset.univ lam fun i ↦
    w i * P.eval (lam i) / sixNodeNodalWeight lam i

private def sixNodeFiniteSecondKindPolynomial
    (lam w : Fin 6 → ℝ) (P : ℝ[X]) : ℝ[X] :=
  (P * sixNodeStieltjesNumerator lam w -
      sixNodeResidualNumerator lam w P) /ₘ
    Lagrange.nodal Finset.univ lam

private theorem sixNodeStieltjesNumerator_eq_of_fixedSheet_recovery
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K : ℝ[X]} {H : ℝ}
    (hQ : Q.IsMonicOfDegree 3)
    (hK : K.IsMonicOfDegree 2)
    (hH : H ≠ 0)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + C H)
    (hrecovery : ∀ i : Fin 6,
      w i * P.eval (lam i) =
        H * sixNodeNodalWeight lam i * K.eval (lam i)) :
    sixNodeStieltjesNumerator lam w = K * Q := by
  have hKQdeg : (K * Q).degree <
      ((Finset.univ : Finset (Fin 6)).card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree
      (mul_ne_zero hK.monic.ne_zero hQ.monic.ne_zero)]
    rw [Polynomial.natDegree_mul hK.monic.ne_zero hQ.monic.ne_zero,
      hK.natDegree_eq, hQ.natDegree_eq]
    norm_num
  unfold sixNodeStieltjesNumerator
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
    (s := Finset.univ) (v := lam)
    (r := fun i ↦ w i / sixNodeNodalWeight lam i)
    hlam.injOn hKQdeg
  intro i hi
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  have hprod : P.eval (lam i) * Q.eval (lam i) = H := by
    have h := congrArg (fun R : ℝ[X] ↦ R.eval (lam i)) hfixed
    simp only [eval_mul, eval_add, eval_C] at h
    rw [sixNodeNodalPolynomial_eval_node] at h
    simpa using h
  have hPi : P.eval (lam i) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact hH hprod.symm
  simp only [eval_mul]
  apply (eq_div_iff hc).2
  apply mul_left_cancel₀ hPi
  calc
    P.eval (lam i) *
          ((K.eval (lam i) * Q.eval (lam i)) *
            sixNodeNodalWeight lam i) =
        (P.eval (lam i) * Q.eval (lam i)) *
          (sixNodeNodalWeight lam i * K.eval (lam i)) := by ring
    _ = H * (sixNodeNodalWeight lam i * K.eval (lam i)) := by
      rw [hprod]
    _ = w i * P.eval (lam i) := by
      rw [hrecovery i]
      ring
    _ = P.eval (lam i) * w i := by ring

private theorem sixNodeResidualNumerator_eq_of_recovery
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P K : ℝ[X]} {H : ℝ}
    (hK : K.IsMonicOfDegree 2)
    (hrecovery : ∀ i : Fin 6,
      w i * P.eval (lam i) =
        H * sixNodeNodalWeight lam i * K.eval (lam i)) :
    sixNodeResidualNumerator lam w P = C H * K := by
  have hdeg : (C H * K).degree <
      ((Finset.univ : Finset (Fin 6)).card : WithBot ℕ) := by
    change (C H * K).degree < (6 : WithBot ℕ)
    have hnat : (C H * K).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le H K).trans hK.natDegree_eq.le
    have hnatlt : (C H * K).natDegree < 6 :=
      lt_of_le_of_lt hnat (by norm_num)
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr hnatlt)
  unfold sixNodeResidualNumerator
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
    (s := Finset.univ) (v := lam)
    (r := fun i ↦ w i * P.eval (lam i) /
      sixNodeNodalWeight lam i) hlam.injOn hdeg
  intro i hi
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  simp only [eval_mul, eval_C]
  apply (eq_div_iff hc).2
  simpa [mul_assoc, mul_comm, mul_left_comm] using (hrecovery i).symm

private theorem sixNodeFiniteSecondKindPolynomial_eq_explicit
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K : ℝ[X]} {H : ℝ}
    (hQ : Q.IsMonicOfDegree 3)
    (hK : K.IsMonicOfDegree 2)
    (hH : H ≠ 0)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + C H)
    (hrecovery : ∀ i : Fin 6,
      w i * P.eval (lam i) =
        H * sixNodeNodalWeight lam i * K.eval (lam i)) :
    sixNodeFiniteSecondKindPolynomial lam w P = K := by
  have hS := sixNodeStieltjesNumerator_eq_of_fixedSheet_recovery
    hlam hQ hK hH hfixed hrecovery
  have hT := sixNodeResidualNumerator_eq_of_recovery
    hlam hK hrecovery
  unfold sixNodeFiniteSecondKindPolynomial
  rw [hS, hT]
  have hnum : P * (K * Q) - C H * K =
      Lagrange.nodal Finset.univ lam * K := by
    calc
      P * (K * Q) - C H * K = K * (P * Q - C H) := by ring
      _ = K * sixNodeNodalPolynomial lam := by rw [hfixed]; ring
      _ = Lagrange.nodal Finset.univ lam * K := by
        simp [sixNodeNodalPolynomial, mul_comm]
  rw [hnum]
  exact Polynomial.mul_divByMonic_cancel_left _ Lagrange.nodal_monic

/-! ## Recurrence description of the same second-kind polynomial -/

@[simp] private theorem sixNodeResidualNumerator_zero
    (lam w : Fin 6 → ℝ) :
    sixNodeResidualNumerator lam w 0 = 0 := by
  simp [sixNodeResidualNumerator, Lagrange.interpolate_apply]

@[simp] private theorem sixNodeResidualNumerator_sub
    (lam w : Fin 6 → ℝ) (P Q : ℝ[X]) :
    sixNodeResidualNumerator lam w (P - Q) =
      sixNodeResidualNumerator lam w P -
        sixNodeResidualNumerator lam w Q := by
  unfold sixNodeResidualNumerator
  have hr :
      (fun i ↦ w i * (P - Q).eval (lam i) /
          sixNodeNodalWeight lam i) =
        (fun i ↦ w i * P.eval (lam i) /
          sixNodeNodalWeight lam i) -
        (fun i ↦ w i * Q.eval (lam i) /
          sixNodeNodalWeight lam i) := by
    funext i
    simp only [Pi.sub_apply, eval_sub]
    ring
  rw [hr]
  exact LinearMap.map_sub _ _ _

@[simp] private theorem sixNodeResidualNumerator_C_mul
    (lam w : Fin 6 → ℝ) (a : ℝ) (P : ℝ[X]) :
    sixNodeResidualNumerator lam w (C a * P) =
      C a * sixNodeResidualNumerator lam w P := by
  unfold sixNodeResidualNumerator
  have hr :
      (fun i ↦ w i * (C a * P).eval (lam i) /
          sixNodeNodalWeight lam i) =
        a • (fun i ↦ w i * P.eval (lam i) /
          sixNodeNodalWeight lam i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C]
    ring
  rw [hr, LinearMap.map_smul]
  simp [smul_eq_C_mul]

private theorem sixNode_X_sub_C_mul_lagrangeBasis
    (lam : Fin 6 → ℝ) (i : Fin 6) :
    (X - C (lam i)) * Lagrange.basis Finset.univ lam i =
      C (sixNodeNodalWeight lam i) *
        Lagrange.nodal Finset.univ lam := by
  have hi : i ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ i
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div
      (s := Finset.univ) (v := lam) (i := i) hi,
    ← Lagrange.nodal_erase_eq_nodal_div
      (s := Finset.univ) (v := lam) (i := i) hi,
    Lagrange.nodal_eq_mul_nodal_erase
      (s := Finset.univ) (v := lam) (i := i) hi]
  simp only [sixNodeNodalWeight]
  ring

private theorem sixNodeResidualNumerator_X_mul
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (P : ℝ[X]) :
    sixNodeResidualNumerator lam w (X * P) =
      X * sixNodeResidualNumerator lam w P -
        C (∑ i, w i * P.eval (lam i)) *
          Lagrange.nodal Finset.univ lam := by
  let D := Lagrange.nodal Finset.univ lam
  unfold sixNodeResidualNumerator
  simp only [eval_mul, eval_X, Lagrange.interpolate_apply,
    Finset.sum_filter, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  have hconstant :
      C (∑ i, w i * P.eval (lam i)) * D =
        ∑ i, C (w i * P.eval (lam i)) * D := by
    rw [map_sum, Finset.sum_mul]
  rw [show Lagrange.nodal Finset.univ lam = D by rfl,
    hconstant, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc : sixNodeNodalWeight lam i ≠ 0 :=
    sixNode_nodalWeight_ne_zero hlam i
  have hbasis := sixNode_X_sub_C_mul_lagrangeBasis lam i
  calc
    C (w i * (lam i * P.eval (lam i)) /
          sixNodeNodalWeight lam i) *
        Lagrange.basis Finset.univ lam i =
        C (w i * P.eval (lam i) / sixNodeNodalWeight lam i) *
          (C (lam i) * Lagrange.basis Finset.univ lam i) := by
            have hs : w i * (lam i * P.eval (lam i)) /
                sixNodeNodalWeight lam i =
              (w i * P.eval (lam i) /
                sixNodeNodalWeight lam i) * lam i := by ring
            rw [hs, map_mul]
            ring
    _ = X *
          (C (w i * P.eval (lam i) / sixNodeNodalWeight lam i) *
            Lagrange.basis Finset.univ lam i) -
          C (w i * P.eval (lam i)) * D := by
            have hscale : C (w i * P.eval (lam i)) =
                C (w i * P.eval (lam i) /
                  sixNodeNodalWeight lam i) *
                C (sixNodeNodalWeight lam i) := by
              rw [← map_mul]
              congr 1
              field_simp [hc]
            change (X - C (lam i)) *
                Lagrange.basis Finset.univ lam i =
              C (sixNodeNodalWeight lam i) * D at hbasis
            rw [hscale]
            rw [show
              (C (w i * P.eval (lam i) /
                    sixNodeNodalWeight lam i) *
                  C (sixNodeNodalWeight lam i)) * D =
                C (w i * P.eval (lam i) /
                    sixNodeNodalWeight lam i) *
                  (C (sixNodeNodalWeight lam i) * D) by ring,
              ← hbasis]
            ring

private def sixNodeSecondKindNumerator
    (lam w : Fin 6 → ℝ) (P : ℝ[X]) : ℝ[X] :=
  P * sixNodeStieltjesNumerator lam w -
    sixNodeResidualNumerator lam w P

private theorem sixNodeSecondKindNumerator_X_sub_C_mul
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (a : ℝ) (P : ℝ[X]) :
    sixNodeSecondKindNumerator lam w ((X - C a) * P) =
      (X - C a) * sixNodeSecondKindNumerator lam w P +
        C (∑ i, w i * P.eval (lam i)) *
          Lagrange.nodal Finset.univ lam := by
  rw [show (X - C a) * P = X * P - C a * P by ring]
  unfold sixNodeSecondKindNumerator
  rw [sixNodeResidualNumerator_sub,
    sixNodeResidualNumerator_X_mul hlam,
    sixNodeResidualNumerator_C_mul]
  ring

private theorem sixNodeSecondKindNumerator_sub_C_mul
    (lam w : Fin 6 → ℝ) (P Q : ℝ[X]) (b : ℝ) :
    sixNodeSecondKindNumerator lam w (P - C b * Q) =
      sixNodeSecondKindNumerator lam w P -
        C b * sixNodeSecondKindNumerator lam w Q := by
  unfold sixNodeSecondKindNumerator
  rw [sixNodeResidualNumerator_sub,
    sixNodeResidualNumerator_C_mul]
  ring

private theorem sixNodeResidualNumerator_one_eq_stieltjes
    (lam w : Fin 6 → ℝ) :
    sixNodeResidualNumerator lam w 1 =
      sixNodeStieltjesNumerator lam w := by
  unfold sixNodeResidualNumerator sixNodeStieltjesNumerator
  congr 2
  funext i
  simp

@[simp] private theorem sixNodeSecondKindNumerator_one
    (lam w : Fin 6 → ℝ) :
    sixNodeSecondKindNumerator lam w 1 = 0 := by
  simp [sixNodeSecondKindNumerator,
    sixNodeResidualNumerator_one_eq_stieltjes]

private theorem sixNodeFiniteSecondKindPolynomial_eq_of_jacobiRecurrence
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {L R P : ℝ[X]} {a₀ a₁ a₂ b₁ b₂ : ℝ}
    (hmass : ∑ i, w i = 1)
    (hL : L = X - C a₀)
    (hR : R = (X - C a₁) * L - C b₁)
    (hP : P = (X - C a₂) * R - C b₂ * L)
    (hLzero : ∑ i, w i * L.eval (lam i) = 0)
    (hRzero : ∑ i, w i * R.eval (lam i) = 0) :
    sixNodeFiniteSecondKindPolynomial lam w P =
      (X - C a₂) * (X - C a₁) - C b₂ := by
  let D := Lagrange.nodal Finset.univ lam
  have hNL : sixNodeSecondKindNumerator lam w L = D := by
    rw [hL, show X - C a₀ = (X - C a₀) * 1 by simp,
      sixNodeSecondKindNumerator_X_sub_C_mul hlam]
    simp [hmass, D]
  have hNR : sixNodeSecondKindNumerator lam w R =
      D * (X - C a₁) := by
    rw [hR, show C b₁ = C b₁ * 1 by simp,
      sixNodeSecondKindNumerator_sub_C_mul,
      sixNodeSecondKindNumerator_X_sub_C_mul hlam,
      hNL, sixNodeSecondKindNumerator_one, hLzero]
    simp only [map_zero, zero_mul, add_zero]
    ring
  have hNP : sixNodeSecondKindNumerator lam w P =
      D * ((X - C a₂) * (X - C a₁) - C b₂) := by
    rw [hP, sixNodeSecondKindNumerator_sub_C_mul,
      sixNodeSecondKindNumerator_X_sub_C_mul hlam,
      hNR, hNL, hRzero]
    simp only [map_zero, zero_mul, add_zero]
    ring
  unfold sixNodeFiniteSecondKindPolynomial
  change sixNodeSecondKindNumerator lam w P /ₘ D = _
  rw [hNP]
  exact Polynomial.mul_divByMonic_cancel_left _ Lagrange.nodal_monic

/-! ## Exact positive six-node three-term recurrence -/

private def sixNodeOneStepWeightPolynomial
    (lam w : Fin 6 → ℝ) : ℝ[X] :=
  X - C (∑ i, w i * lam i)

private theorem sixNodeOneStepWeightPolynomial_isMonicOfDegree
    (lam w : Fin 6 → ℝ) :
    (sixNodeOneStepWeightPolynomial lam w).IsMonicOfDegree 1 :=
  Polynomial.isMonicOfDegree_X_sub_one _

private theorem sixNodeOneStepWeightPolynomial_moment_zero
    {lam w : Fin 6 → ℝ} (hmass : ∑ i, w i = 1) :
    finitePolynomialMoment lam w
      (sixNodeOneStepWeightPolynomial lam w) 0 = 0 := by
  unfold finitePolynomialMoment sixNodeOneStepWeightPolynomial
  simp only [eval_sub, eval_X, eval_C, pow_zero, mul_one]
  calc
    (∑ x, w x * (lam x - ∑ i, w i * lam i)) =
        (∑ x, w x * lam x) -
          (∑ i, w i * lam i) * (∑ x, w x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [hmass]; ring

private theorem finitePolynomialMoment_monicLinear_one_eq_energy_six
    {lam w : Fin 6 → ℝ} {L : ℝ[X]}
    (hL : L.IsMonicOfDegree 1)
    (hLzero : finitePolynomialMoment lam w L 0 = 0) :
    finitePolynomialMoment lam w L 1 =
      ∑ i, w i * L.eval (lam i) ^ 2 := by
  obtain ⟨c, hc⟩ := Polynomial.isMonicOfDegree_one_iff.mp hL
  have hLeval (t : ℝ) : L.eval t = t + c := by
    rw [hc]
    simp
  calc
    finitePolynomialMoment lam w L 1 =
        ∑ i, w i * L.eval (lam i) *
          (L.eval (lam i) - c) := by
      unfold finitePolynomialMoment
      apply Finset.sum_congr rfl
      intro i _
      rw [hLeval]
      ring
    _ = (∑ i, w i * L.eval (lam i) ^ 2) -
          c * finitePolynomialMoment lam w L 0 := by
      unfold finitePolynomialMoment
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, w i * L.eval (lam i) ^ 2 := by
      rw [hLzero]
      ring

private theorem finitePolynomialEnergy_pos_of_positive_six
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {P : ℝ[X]} (hPne : P ≠ 0)
    (hPdeg : P.natDegree < 6) :
    0 < ∑ i, w i * P.eval (lam i) ^ 2 := by
  have hexists : ∃ i : Fin 6, P.eval (lam i) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : P = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        P hlam hall
      simpa using hPdeg
    exact hPne hzero
  obtain ⟨i, hi⟩ := hexists
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hw j).le (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ i,
      mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

private theorem polynomial_eq_zero_of_natDegree_le_zero_of_unitMass_moment_six
    {lam w : Fin 6 → ℝ} {E : ℝ[X]}
    (hmass : ∑ i, w i = 1) (hEdeg : E.natDegree ≤ 0)
    (hEzero : finitePolynomialMoment lam w E 0 = 0) :
    E = 0 := by
  rw [Polynomial.eq_C_of_natDegree_le_zero hEdeg] at hEzero ⊢
  unfold finitePolynomialMoment at hEzero
  simp only [eval_C, pow_zero, mul_one] at hEzero
  rw [← Finset.sum_mul, hmass, one_mul] at hEzero
  simp [hEzero]

private theorem affine_orthogonal_eq_coeff_one_mul_monicLinear_six
    {lam w : Fin 6 → ℝ} {L E : ℝ[X]}
    (hmass : ∑ i, w i = 1)
    (hL : L.IsMonicOfDegree 1)
    (hLzero : finitePolynomialMoment lam w L 0 = 0)
    (hEdeg : E.natDegree ≤ 1)
    (hEzero : finitePolynomialMoment lam w E 0 = 0) :
    E = C (E.coeff 1) * L := by
  let F := E - C (E.coeff 1) * L
  have hL1 : L.coeff 1 = 1 :=
    (Polynomial.isMonicOfDegree_iff L 1).mp hL |>.2
  have hFdeg1 : F.natDegree ≤ 1 := by
    dsimp [F]
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le hEdeg ((Polynomial.natDegree_C_mul_le _ _).trans
      hL.natDegree_eq.le)
  have hF1 : F.coeff 1 = 0 := by simp [F, hL1]
  have hFdeg : F.natDegree ≤ 0 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn1 : n = 1
    · simpa [hn1] using hF1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (hFdeg1.trans_lt (by omega))
  have hFzero : finitePolynomialMoment lam w F 0 = 0 := by
    dsimp [F]
    simp [hEzero, hLzero]
  have hF : F = 0 :=
    polynomial_eq_zero_of_natDegree_le_zero_of_unitMass_moment_six
      hmass hFdeg hFzero
  exact sub_eq_zero.mp hF

private theorem finitePositiveSixNode_exists_jacobiRecurrence
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hdet2 : (finiteMomentGram 2 lam w).det ≠ 0)
    (hdet3 : (finiteMomentGram 3 lam w).det ≠ 0) :
    ∃ a₀ a₁ a₂ b₁ b₂ : ℝ,
      0 < b₁ ∧ 0 < b₂ ∧
      sixNodeOneStepWeightPolynomial lam w = X - C a₀ ∧
      twoStepWeightPolynomial lam w =
        (X - C a₁) * sixNodeOneStepWeightPolynomial lam w - C b₁ ∧
      threeStepWeightPolynomial lam w =
        (X - C a₂) * twoStepWeightPolynomial lam w -
          C b₂ * sixNodeOneStepWeightPolynomial lam w ∧
      twoStepWeightPolynomialEnergy lam w = b₁ * b₂ := by
  let L := sixNodeOneStepWeightPolynomial lam w
  let R := twoStepWeightPolynomial lam w
  let P := threeStepWeightPolynomial lam w
  let H₁ := ∑ i, w i * L.eval (lam i) ^ 2
  let H₂ := ∑ i, w i * R.eval (lam i) ^ 2
  have hL : L.IsMonicOfDegree 1 :=
    sixNodeOneStepWeightPolynomial_isMonicOfDegree lam w
  have hR : R.IsMonicOfDegree 2 :=
    twoStepWeightPolynomial_isMonicOfDegree lam w
  have hP : P.IsMonicOfDegree 3 :=
    threeStepWeightPolynomial_isMonicOfDegree lam w
  have hL0 : finitePolynomialMoment lam w L 0 = 0 :=
    sixNodeOneStepWeightPolynomial_moment_zero hmass
  have hRorth : ∀ j : Fin 2,
      finitePolynomialMoment lam w R (j : ℕ) = 0 :=
    twoStepWeightPolynomial_orthogonal lam w hdet2
  have hPorth : ∀ j : Fin 3,
      finitePolynomialMoment lam w P (j : ℕ) = 0 := by
    intro j
    simpa [P, finitePolynomialMoment, threeStepWeightPolynomial_eval,
      threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam w hdet3 j
  have hR0 : finitePolynomialMoment lam w R 0 = 0 := hRorth 0
  have hR1 : finitePolynomialMoment lam w R 1 = 0 := hRorth 1
  have hP0 : finitePolynomialMoment lam w P 0 = 0 := hPorth 0
  have hP1 : finitePolynomialMoment lam w P 1 = 0 := hPorth 1
  have hH₁ : 0 < H₁ := by
    exact finitePolynomialEnergy_pos_of_positive_six hlam hw
      hL.monic.ne_zero (by rw [hL.natDegree_eq]; omega)
  have hH₂ : 0 < H₂ := by
    exact finitePolynomialEnergy_pos_of_positive_six hlam hw
      hR.monic.ne_zero (by rw [hR.natDegree_eq]; omega)
  obtain ⟨c₀, hLform⟩ := Polynomial.isMonicOfDegree_one_iff.mp hL
  let a₀ := -c₀
  let a₁ := c₀ - R.coeff 1
  let b₁ := H₁
  have hLchart : L = X - C a₀ := by
    rw [hLform]
    simp [a₀]
  let Raux := (X - C a₁) * L - C b₁
  have hRdiffDeg : (R - Raux).natDegree ≤ 0 := by
    have hR2 : R.coeff 2 = 1 :=
      (Polynomial.isMonicOfDegree_iff R 2).mp hR |>.2
    have hL1coeff : L.coeff 1 = 1 :=
      (Polynomial.isMonicOfDegree_iff L 1).mp hL |>.2
    have hL2 : L.coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (hL.natDegree_eq.trans_lt (by omega))
    have hL0coeff : L.coeff 0 = c₀ := by
      rw [hLform]
      simp
    have hprod2 : ((X - C a₁) * L).coeff 2 = 1 := by
      have h := Polynomial.coeff_X_sub_C_mul
        (p := L) (r := a₁) (a := 1)
      simpa [hL1coeff, hL2] using h
    have hprod1 : ((X - C a₁) * L).coeff 1 = R.coeff 1 := by
      have h := Polynomial.coeff_X_sub_C_mul
        (p := L) (r := a₁) (a := 0)
      rw [h, hL1coeff, hL0coeff]
      dsimp [a₁]
      ring
    have hRaux2 : Raux.coeff 2 = 1 := by
      dsimp [Raux]
      rw [Polynomial.coeff_sub, hprod2]
      simp
    have hRaux1 : Raux.coeff 1 = R.coeff 1 := by
      dsimp [Raux]
      rw [Polynomial.coeff_sub, hprod1]
      simp
    have hdiff2 : (R - Raux).coeff 2 = 0 := by
      rw [Polynomial.coeff_sub, hR2, hRaux2, sub_self]
    have hdiff1 : (R - Raux).coeff 1 = 0 := by
      rw [Polynomial.coeff_sub, hRaux1, sub_self]
    have hdiffDeg2 : (R - Raux).natDegree ≤ 2 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le hR.natDegree_eq.le
      dsimp [Raux]
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · calc
          ((X - C a₁) * L).natDegree ≤
              (X - C a₁).natDegree + L.natDegree := natDegree_mul_le
          _ = 1 + 1 := by rw [Polynomial.natDegree_X_sub_C,
            hL.natDegree_eq]
          _ = 2 := by omega
      · simp
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn1 : n = 1
    · simpa [hn1] using hdiff1
    by_cases hn2 : n = 2
    · simpa [hn2] using hdiff2
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (hdiffDeg2.trans_lt (by omega))
  have hL1 : finitePolynomialMoment lam w L 1 = H₁ :=
    finitePolynomialMoment_monicLinear_one_eq_energy_six hL hL0
  have hRaux0 : finitePolynomialMoment lam w Raux 0 = 0 := by
    dsimp [Raux, b₁]
    rw [finitePolynomialMoment_sub,
      finitePolynomialMoment_X_sub_C_mul]
    have hC : finitePolynomialMoment lam w (C H₁) 0 = H₁ := by
      unfold finitePolynomialMoment
      simp only [eval_C, pow_zero, mul_one]
      rw [← Finset.sum_mul, hmass, one_mul]
    rw [hL1, hL0, hC]
    ring
  have hRrec : R = Raux := by
    apply sub_eq_zero.mp
    apply polynomial_eq_zero_of_natDegree_le_zero_of_unitMass_moment_six
      hmass hRdiffDeg
    rw [finitePolynomialMoment_sub, hR0, hRaux0]
    ring
  let a₂ := R.coeff 1 - P.coeff 2
  let E := P - (X - C a₂) * R
  have hEdeg : E.natDegree ≤ 1 := by
    have hP3 : P.coeff 3 = 1 :=
      (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
    have hR2 : R.coeff 2 = 1 :=
      (Polynomial.isMonicOfDegree_iff R 2).mp hR |>.2
    have hR3 : R.coeff 3 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (hR.natDegree_eq.trans_lt (by omega))
    have hprod3 : ((X - C a₂) * R).coeff 3 = 1 := by
      have h := Polynomial.coeff_X_sub_C_mul
        (p := R) (r := a₂) (a := 2)
      simpa [hR2, hR3] using h
    have hprod2 : ((X - C a₂) * R).coeff 2 = P.coeff 2 := by
      have h := Polynomial.coeff_X_sub_C_mul
        (p := R) (r := a₂) (a := 1)
      rw [h, hR2]
      dsimp [a₂]
      ring
    have hE3 : E.coeff 3 = 0 := by
      dsimp [E]
      rw [Polynomial.coeff_sub, hP3, hprod3, sub_self]
    have hE2 : E.coeff 2 = 0 := by
      dsimp [E]
      rw [Polynomial.coeff_sub, hprod2, sub_self]
    have hEdeg3 : E.natDegree ≤ 3 := by
      dsimp [E]
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le hP.natDegree_eq.le
      calc
        ((X - C a₂) * R).natDegree ≤
            (X - C a₂).natDegree + R.natDegree := natDegree_mul_le
        _ = 1 + 2 := by rw [Polynomial.natDegree_X_sub_C,
          hR.natDegree_eq]
        _ = 3 := by omega
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn2 : n = 2
    · simpa [hn2] using hE2
    by_cases hn3 : n = 3
    · simpa [hn3] using hE3
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (hEdeg3.trans_lt (by omega))
  have hE0 : finitePolynomialMoment lam w E 0 = 0 := by
    dsimp [E]
    rw [finitePolynomialMoment_sub,
      finitePolynomialMoment_X_sub_C_mul]
    rw [hP0, hR0, hR1]
    ring
  have hEspan : E = C (E.coeff 1) * L :=
    affine_orthogonal_eq_coeff_one_mul_monicLinear_six
      hmass hL hL0 hEdeg hE0
  have hR2moment : finitePolynomialMoment lam w R 2 = H₂ :=
    finitePolynomialMoment_monicQuadratic_two_eq_energy
      hR (hRorth 0) (hRorth 1)
  have hE1 : finitePolynomialMoment lam w E 1 = -H₂ := by
    dsimp [E]
    rw [finitePolynomialMoment_sub,
      finitePolynomialMoment_X_sub_C_mul]
    rw [hP1, hR1, hR2moment]
    norm_num
  have hEcoeff : E.coeff 1 = -(H₂ / H₁) := by
    have hmom := congrArg
      (fun S : ℝ[X] ↦ finitePolynomialMoment lam w S 1) hEspan
    rw [finitePolynomialMoment_C_mul, hL1, hE1] at hmom
    rw [show -(H₂ / H₁) = (-H₂) / H₁ by ring]
    exact (eq_div_iff hH₁.ne').2 hmom.symm
  let b₂ := H₂ / H₁
  have hPrec : P = (X - C a₂) * R - C b₂ * L := by
    have hEeq : E = -C b₂ * L := by
      rw [hEspan, hEcoeff]
      simp [b₂]
    dsimp [E] at hEeq
    calc
      P = (P - (X - C a₂) * R) + (X - C a₂) * R := by ring
      _ = (-C b₂ * L) + (X - C a₂) * R := by rw [hEeq]
      _ = (X - C a₂) * R - C b₂ * L := by ring
  refine ⟨a₀, a₁, a₂, b₁, b₂, ?_, ?_, hLchart, ?_, ?_, ?_⟩
  · simpa [b₁] using hH₁
  · exact div_pos hH₂ hH₁
  · simpa [Raux] using hRrec
  · simpa [P, R, L] using hPrec
  · change H₂ = b₁ * b₂
    dsimp [b₁, b₂]
    field_simp [hH₁.ne']

/-! ## The physical affine chart -/

/-- A positive fixed-sheet six-node phase whose recovered quadratic has
roots `rho < sigma` admits the exact affine Jacobi chart used in the
external-response sign calculation. -/
theorem finitePositiveSixNode_exists_affineJacobiChart
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    {rho sigma : ℝ} (hrhosigma : rho < sigma)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma) :
    ∃ a b c : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      sixNodeCanonicalCubic lam w =
        sixNodeAffinePhaseCubic rho sigma a b c ∧
      twoStepWeightPolynomial lam w =
        sixNodeAffinePrecedingQuadratic rho sigma a b c ∧
      twoStepWeightPolynomialEnergy lam w =
        sixNodeAffinePrecedingNorm rho sigma b c := by
  have hdet2 := sixNode_finiteMomentGram_two_det_ne_zero hlam hw
  have hdet3 := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  let P := threeStepWeightPolynomial lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hPcanonical : P = sixNodeCanonicalCubic lam w := by
    exact threeStepWeightPolynomial_eq_sixNodeCanonicalCubic lam w
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using sixNodeCanonicalCubic_isMonicOfDegree
      lam (threeStepWeightMap lam w)
  have hK : K.IsMonicOfDegree 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet3 hHpos.ne'
  have hrec : ∀ i : Fin 6,
      w i * P.eval (lam i) =
        threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          K.eval (lam i) := by
    intro i
    simpa [P, K, hPcanonical] using
      sixNode_explicit_recovery_identity_of_regular
        hlam hdet3 hHpos.ne' i
  have hfixed' : P * Q = sixNodeNodalPolynomial lam +
      C (threeStepWeightEnergy lam w) := by
    simpa [P, Q, hPcanonical] using hfixed
  have hsecondExplicit :
      sixNodeFiniteSecondKindPolynomial lam w P = K :=
    sixNodeFiniteSecondKindPolynomial_eq_explicit
      hlam hQ hK hHpos.ne' hfixed' hrec
  obtain ⟨a₀, a₁, a₂, b₁, b₂, hb₁, hb₂, hL, hR, hPrec, hH⟩ :=
    finitePositiveSixNode_exists_jacobiRecurrence
      hlam hw hmass hdet2 hdet3
  have hLzero : ∑ i,
      w i * (sixNodeOneStepWeightPolynomial lam w).eval (lam i) = 0 := by
    simpa [finitePolynomialMoment] using
      sixNodeOneStepWeightPolynomial_moment_zero hmass
  have hRzero : ∑ i,
      w i * (twoStepWeightPolynomial lam w).eval (lam i) = 0 := by
    simpa [finitePolynomialMoment] using
      twoStepWeightPolynomial_orthogonal lam w hdet2 (0 : Fin 2)
  have hsecondRec :=
    sixNodeFiniteSecondKindPolynomial_eq_of_jacobiRecurrence
      hlam hmass hL hR hPrec hLzero hRzero
  have hKrec :
      (X - C a₂) * (X - C a₁) - C b₂ =
        sixNodeAffineSecondKind rho sigma := by
    calc
      (X - C a₂) * (X - C a₁) - C b₂ =
          sixNodeFiniteSecondKindPolynomial lam w P := hsecondRec.symm
      _ = K := hsecondExplicit
      _ = sixNodeAffineSecondKind rho sigma := by
        simpa [K] using hKchart
  have hcoeff1 := congrArg (fun S : ℝ[X] ↦ S.coeff 1) hKrec
  have hcoeff0 := congrArg (fun S : ℝ[X] ↦ S.coeff 0) hKrec
  simp only [sixNodeAffineSecondKind] at hcoeff1 hcoeff0
  norm_num [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Polynomial.coeff_X] at hcoeff1 hcoeff0
  have haSum : a₁ + a₂ = rho + sigma := by linarith
  have ha₁eq : a₁ = rho + sigma - a₂ := by linarith
  have hb₂eq : b₂ = (a₂ - rho) * (sigma - a₂) := by
    rw [ha₁eq] at hcoeff0
    nlinarith
  have ha₂lo : rho < a₂ := by
    rw [hb₂eq] at hb₂
    nlinarith
  have ha₂hi : a₂ < sigma := by
    rw [hb₂eq] at hb₂
    nlinarith
  let delta := sigma - rho
  let a := (a₀ - rho) / delta
  let b := b₁ / delta ^ 2
  let c := (a₂ - rho) / delta
  have hdelta : 0 < delta := sub_pos.mpr hrhosigma
  have hb : 0 < b := div_pos hb₁ (sq_pos_of_pos hdelta)
  have hc : 0 < c := div_pos (sub_pos.mpr ha₂lo) hdelta
  have hc1 : c < 1 := by
    apply (div_lt_one hdelta).2
    dsimp [delta]
    linarith
  have ha₀scale : rho + delta * a = a₀ := by
    dsimp [a]
    field_simp [hdelta.ne'] <;> ring
  have hb₁scale : delta ^ 2 * b = b₁ := by
    dsimp [b]
    field_simp [pow_ne_zero 2 hdelta.ne']
  have hcscale : delta * c = a₂ - rho := by
    dsimp [c]
    exact mul_div_cancel₀ _ hdelta.ne'
  have ha₂scale : rho + delta * c = a₂ := by
    rw [hcscale]
    ring
  have honeCscale : delta * (1 - c) = sigma - a₂ := by
    calc
      delta * (1 - c) = delta - delta * c := by ring
      _ = delta - (a₂ - rho) := by rw [hcscale]
      _ = sigma - a₂ := by dsimp [delta]; ring
  have ha₁scale : rho + delta * (1 - c) = a₁ := by
    rw [honeCscale, ha₁eq]
    ring
  have hb₂scale : b₂ = delta ^ 2 * c * (1 - c) := by
    rw [hb₂eq]
    calc
      (a₂ - rho) * (sigma - a₂) =
          (delta * c) * (delta * (1 - c)) := by
            rw [hcscale, honeCscale]
      _ = delta ^ 2 * c * (1 - c) := by ring
  have hRchart : twoStepWeightPolynomial lam w =
      sixNodeAffinePrecedingQuadratic rho sigma a b c := by
    rw [hR, hL]
    dsimp [sixNodeAffinePrecedingQuadratic]
    rw [ha₀scale, ha₁scale, hb₁scale]
  have hPchart : P =
      sixNodeAffinePhaseCubic rho sigma a b c := by
    change threeStepWeightPolynomial lam w =
      sixNodeAffinePhaseCubic rho sigma a b c
    rw [hPrec, hR, hL]
    dsimp [sixNodeAffinePhaseCubic]
    rw [ha₀scale, ha₂scale, hb₁scale]
    calc
      (X - C a₂) * ((X - C a₁) * (X - C a₀) - C b₁) -
          C b₂ * (X - C a₀) =
        (X - C a₀) *
            ((X - C a₂) * (X - C a₁) - C b₂) -
          C b₁ * (X - C a₂) := by ring
      _ = (X - C a₀) * sixNodeAffineSecondKind rho sigma -
          C b₁ * (X - C a₂) := by rw [hKrec]
  have hHchart : twoStepWeightPolynomialEnergy lam w =
      sixNodeAffinePrecedingNorm rho sigma b c := by
    rw [hH, hb₂scale]
    dsimp [sixNodeAffinePrecedingNorm,
      fiveNodeNormalizedPrecedingNorm]
    rw [← hb₁scale]
    ring
  exact ⟨a, b, c, hb, hc, hc1,
    hPcanonical.symm.trans hPchart, hRchart, hHchart⟩

/-- Both phases of a positive six-node fixed sheet have compatible affine
Jacobi coordinates for the common recovered root pair. -/
theorem finitePositiveSixNodeFixedSheet_exists_pairedAffineJacobiChart
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    {rho sigma : ℝ} (hrhosigma : rho < sigma)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma) :
    ∃ a b c A B f : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      0 < B ∧ 0 < f ∧ f < 1 ∧
      sixNodeCanonicalCubic lam w =
        sixNodeAffinePhaseCubic rho sigma a b c ∧
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeAffinePhaseCubic rho sigma A B f ∧
      twoStepWeightPolynomial lam w =
        sixNodeAffinePrecedingQuadratic rho sigma a b c ∧
      twoStepWeightPolynomialEnergy lam w =
        sixNodeAffinePrecedingNorm rho sigma b c ∧
      twoStepWeightPolynomial lam (threeStepWeightMap lam w) =
        sixNodeAffinePrecedingQuadratic rho sigma A B f ∧
      twoStepWeightPolynomialEnergy lam (threeStepWeightMap lam w) =
        sixNodeAffinePrecedingNorm rho sigma B f := by
  let w₁ := threeStepWeightMap lam w
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval := sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    hlam hw hfixed
  have hw₁ : ∀ i, 0 < w₁ i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hmass₁ : ∑ i, w₁ i = 1 := by
    simpa [w₁] using threeStepWeightMap_sum hHpos.ne'
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hJpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  obtain ⟨hHnext, hKnext, _⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet hHpos.ne' hdet₁ hJpos.ne' hfixed
  have hreturn : threeStepWeightMap lam w₁ = w := by
    simpa [w₁, threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
        hlam hdet hHpos.ne' hdet₁ hJpos.ne' hfixed
  have hfixed₁ : sixNodeCanonicalCubic lam w₁ *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w₁) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w₁) := by
    rw [hreturn, hHnext]
    calc
      sixNodeCanonicalCubic lam w₁ * sixNodeCanonicalCubic lam w =
          sixNodeCanonicalCubic lam w * sixNodeCanonicalCubic lam w₁ :=
        mul_comm _ _
      _ = sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam w) := by
        simpa [w₁] using hfixed
  have hKchart₁ : sixNodeExplicitRecoveredQuadratic lam w₁ =
      sixNodeAffineSecondKind rho sigma := by
    rw [show sixNodeExplicitRecoveredQuadratic lam w₁ =
        sixNodeExplicitRecoveredQuadratic lam w by simpa [w₁] using hKnext]
    exact hKchart
  obtain ⟨a, b, c, hb, hc, hc1, hP, hR, hHP⟩ :=
    finitePositiveSixNode_exists_affineJacobiChart
      hlam hw hmass hrhosigma hfixed hKchart
  obtain ⟨A, B, f, hB, hf, hf1, hQ, hRQ, hHQ⟩ :=
    finitePositiveSixNode_exists_affineJacobiChart
      hlam hw₁ hmass₁ hrhosigma hfixed₁ hKchart₁
  exact ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
    hP, by simpa [w₁] using hQ, hR, hHP,
    by simpa [w₁] using hRQ, by simpa [w₁] using hHQ⟩

/-- Normal derivative with all positive affine-Jacobi chart premises discharged from
the actual fixed-sheet data. -/
theorem sixNodeExternalReturnedMovingNormalJoint_fderiv_endpoint_signs_of_positiveFixedSheet
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 6 → ℝ} {eta : κ → ℝ} {k : κ}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval (eta k) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (eta k) =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma)
    (hkrho : eta k ≠ rho) (hksigma : eta k ≠ sigma)
    (hregularZero : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0)) :
    let gLower :=
      (fderiv ℝ (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k)
    let gUpper :=
      (fderiv ℝ (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k)
    (((rho < eta k → 0 < gLower) ∧
        (eta k < rho → gLower < 0)) ∧
      ((eta k < sigma → 0 < gUpper) ∧
        (sigma < eta k → gUpper < 0))) := by
  have hKaffine : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma := by
    simpa [sixNodeAffineSecondKind] using hKchart
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hP, hQ, hR, hHP, hRQ, hHQ⟩ :=
    finitePositiveSixNodeFixedSheet_exists_pairedAffineJacobiChart
      hlam hw hmass hrhosigma hfixed hKaffine
  exact sixNodeExternalReturnedMovingNormalJoint_fderiv_endpoint_signs
    hlam hw hfixed hKaffine hP hQ hR hHP hRQ hHQ hneutral
      hrhosigma hb hc hc1 hB hf hf1 hkrho hksigma hregularZero

/-- The lower sign needs only exclusion of the lower root itself. In
particular the neutral external node may coincide with the other recovered
root; the affine response has already cancelled that apparent exception. -/
theorem sixNodeExternalReturnedMovingLowerNormalJoint_fderiv_pos_of_positiveFixedSheet
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 6 → ℝ} {eta : κ → ℝ} {k : κ}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval (eta k) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (eta k) =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma) (hrhoh : rho < eta k)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0)) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
  have hKaffine : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma := by
    simpa [sixNodeAffineSecondKind] using hKchart
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hP, hQ, hR, hHPchart, hRQ, hHQchart⟩ :=
    finitePositiveSixNodeFixedSheet_exists_pairedAffineJacobiChart
      hlam hw hmass hrhosigma hfixed hKaffine
  have hdelta : sigma - rho ≠ 0 :=
    sub_ne_zero.mpr hrhosigma.ne'
  have hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hresponse :=
    sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse_of_jacobiChart
      hlam hw hfixed hKaffine hHP hHQ hP hQ hR hHPchart hRQ hHQchart
        hneutral
  dsimp only at hresponse
  have hfixedDerivative :=
    fderiv_sixNodeExternalReturnedNormalJointEval_zero_apply_external
      eta k rho hlam hw hfixed hregular.1
  dsimp only at hfixedDerivative
  have hmoving :=
    fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_zero_external_eq
      eta k hlam hw hfixed hKchart hrhosigma hregular
  have hneutralChart :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval (eta k) =
          -threeStepWeightEnergy lam w := by
    rw [← hP, ← hQ]
    exact hneutral
  have hsign := sixNodeAffineExternalResponse_eval_rho_sign
    hrhosigma hb hc hc1 hB hf hf1
      (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw)
      (ne_of_gt hrhoh) hneutralChart
  rw [hmoving, hfixedDerivative, hresponse]
  exact hsign.1 hrhoh

/-- Reflected upper sign with only the upper root excluded. -/
theorem sixNodeExternalReturnedMovingUpperNormalJoint_fderiv_pos_of_positiveFixedSheet
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam w : Fin 6 → ℝ} {eta : κ → ℝ} {k : κ}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval (eta k) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (eta k) =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma) (hhsigma : eta k < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0)) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
  have hKaffine : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma := by
    simpa [sixNodeAffineSecondKind] using hKchart
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hP, hQ, hR, hHPchart, hRQ, hHQchart⟩ :=
    finitePositiveSixNodeFixedSheet_exists_pairedAffineJacobiChart
      hlam hw hmass hrhosigma hfixed hKaffine
  have hdelta : sigma - rho ≠ 0 :=
    sub_ne_zero.mpr hrhosigma.ne'
  have hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hresponse :=
    sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse_of_jacobiChart
      hlam hw hfixed hKaffine hHP hHQ hP hQ hR hHPchart hRQ hHQchart
        hneutral
  dsimp only at hresponse
  have hfixedDerivative :=
    fderiv_sixNodeExternalReturnedNormalJointEval_zero_apply_external
      eta k sigma hlam hw hfixed hregular.1
  dsimp only at hfixedDerivative
  have hmoving :=
    fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_zero_external_eq
      eta k hlam hw hfixed hKchart hrhosigma hregular
  have hneutralChart :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval (eta k) =
          -threeStepWeightEnergy lam w := by
    rw [← hP, ← hQ]
    exact hneutral
  have hsign := sixNodeAffineExternalResponse_eval_sigma_sign
    hrhosigma hb hc hc1 hB hf hf1
      (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw)
      (ne_of_lt hhsigma) hneutralChart
  rw [hmoving, hfixedDerivative, hresponse]
  exact hsign.1 hhsigma

end

end ProofProject
