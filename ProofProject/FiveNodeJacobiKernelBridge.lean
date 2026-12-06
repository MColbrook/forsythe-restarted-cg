module

public import ProofProject.FiniteJacobiChart
public import ProofProject.FiveNodeSecondKindBridge
public import ProofProject.FiveNodeExternalNormalizedResponseBridge

@[expose] public section


/-!
# Positive five-node Jacobi and kernel bridge

This file derives the local data used in root response from finite orthogonality.
In particular, the common second-kind quadratic, the preceding monic
quadratic, and its squared norm are tied together without appealing to an
external Jacobi-matrix convention.
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 5000000

open scoped BigOperators
open Polynomial

/-! ## Polynomial numerators for the finite second-kind transform -/

@[simp]
theorem fiveNodeResidualNumerator_zero
    (lam w : Fin 5 → ℝ) :
    fiveNodeResidualNumerator lam w 0 = 0 := by
  simp [fiveNodeResidualNumerator, Lagrange.interpolate_apply]

@[simp]
theorem fiveNodeResidualNumerator_add
    (lam w : Fin 5 → ℝ) (P Q : ℝ[X]) :
    fiveNodeResidualNumerator lam w (P + Q) =
      fiveNodeResidualNumerator lam w P +
        fiveNodeResidualNumerator lam w Q := by
  unfold fiveNodeResidualNumerator
  have hr :
      (fun i ↦ w i * (P + Q).eval (lam i) /
          fiveNodeNodalWeight lam i) =
        (fun i ↦ w i * P.eval (lam i) /
          fiveNodeNodalWeight lam i) +
        (fun i ↦ w i * Q.eval (lam i) /
          fiveNodeNodalWeight lam i) := by
    funext i
    simp only [Pi.add_apply, eval_add]
    ring
  rw [hr]
  exact LinearMap.map_add _ _ _

@[simp]
theorem fiveNodeResidualNumerator_sub
    (lam w : Fin 5 → ℝ) (P Q : ℝ[X]) :
    fiveNodeResidualNumerator lam w (P - Q) =
      fiveNodeResidualNumerator lam w P -
        fiveNodeResidualNumerator lam w Q := by
  unfold fiveNodeResidualNumerator
  have hr :
      (fun i ↦ w i * (P - Q).eval (lam i) /
          fiveNodeNodalWeight lam i) =
        (fun i ↦ w i * P.eval (lam i) /
          fiveNodeNodalWeight lam i) -
        (fun i ↦ w i * Q.eval (lam i) /
          fiveNodeNodalWeight lam i) := by
    funext i
    simp only [Pi.sub_apply, eval_sub]
    ring
  rw [hr]
  exact LinearMap.map_sub _ _ _

@[simp]
theorem fiveNodeResidualNumerator_C_mul
    (lam w : Fin 5 → ℝ) (a : ℝ) (P : ℝ[X]) :
    fiveNodeResidualNumerator lam w (C a * P) =
      C a * fiveNodeResidualNumerator lam w P := by
  unfold fiveNodeResidualNumerator
  have hr :
      (fun i ↦ w i * (C a * P).eval (lam i) /
          fiveNodeNodalWeight lam i) =
        a • (fun i ↦ w i * P.eval (lam i) /
          fiveNodeNodalWeight lam i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, eval_C]
    ring
  rw [hr, LinearMap.map_smul]
  simp [smul_eq_C_mul]

theorem fiveNodeResidualNumerator_degree_lt_five
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (P : ℝ[X]) :
    (fiveNodeResidualNumerator lam w P).degree < 5 := by
  exact Lagrange.degree_interpolate_lt _ hlam.injOn

/-- The leading coefficient of a residual numerator is its finite integral.
This is the polynomial form of the first term in the expansion at infinity
of the finite Stieltjes transform. -/
theorem fiveNodeResidualNumerator_coeff_four
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (P : ℝ[X]) :
    (fiveNodeResidualNumerator lam w P).coeff 4 =
      ∑ i, w i * P.eval (lam i) := by
  have h := lagrange_five_coeff_four (f :=
      fiveNodeResidualNumerator lam w P) hlam
    (fiveNodeResidualNumerator_degree_lt_five (w := w) hlam P)
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  rw [show (fiveNodeResidualNumerator lam w P).eval (lam i) =
      w i * P.eval (lam i) / fiveNodeNodalWeight lam i by
    unfold fiveNodeResidualNumerator
    exact Lagrange.eval_interpolate_at_node
      (r := fun j ↦ w j * P.eval (lam j) / fiveNodeNodalWeight lam j)
      hlam.injOn hi]
  field_simp [hc]
  rfl

/-- Removing one nodal factor from the monic quintic gives the corresponding
Lagrange basis, with its exact nodal-weight normalization. -/
theorem fiveNode_X_sub_C_mul_lagrangeBasis
    (lam : Fin 5 → ℝ) (i : Fin 5) :
    (X - C (lam i)) * Lagrange.basis Finset.univ lam i =
      C (fiveNodeNodalWeight lam i) *
        Lagrange.nodal Finset.univ lam := by
  have hi : i ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ i
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div
      (s := Finset.univ) (v := lam) (i := i) hi,
    ← Lagrange.nodal_erase_eq_nodal_div
      (s := Finset.univ) (v := lam) (i := i) hi,
    Lagrange.nodal_eq_mul_nodal_erase
      (s := Finset.univ) (v := lam) (i := i) hi]
  simp only [fiveNodeNodalWeight]
  ring

/-- Multiplication by the spectral variable in a residual numerator.  The
degree-five correction is exactly the monic nodal quintic. -/
theorem fiveNodeResidualNumerator_X_mul
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (P : ℝ[X]) :
    fiveNodeResidualNumerator lam w (X * P) =
      X * fiveNodeResidualNumerator lam w P -
        C (∑ i, w i * P.eval (lam i)) *
          Lagrange.nodal Finset.univ lam := by
  let D := Lagrange.nodal Finset.univ lam
  unfold fiveNodeResidualNumerator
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
  have hc : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hbasis := fiveNode_X_sub_C_mul_lagrangeBasis lam i
  calc
    C (w i * (lam i * P.eval (lam i)) /
          fiveNodeNodalWeight lam i) *
        Lagrange.basis Finset.univ lam i =
        C (w i * P.eval (lam i) / fiveNodeNodalWeight lam i) *
          (C (lam i) * Lagrange.basis Finset.univ lam i) := by
            have hs : w i * (lam i * P.eval (lam i)) /
                fiveNodeNodalWeight lam i =
              (w i * P.eval (lam i) /
                fiveNodeNodalWeight lam i) * lam i := by ring
            rw [hs, map_mul]
            ring
    _ = X *
          (C (w i * P.eval (lam i) / fiveNodeNodalWeight lam i) *
            Lagrange.basis Finset.univ lam i) -
          C (w i * P.eval (lam i)) * D := by
            change C (w i * P.eval (lam i) /
                fiveNodeNodalWeight lam i) *
                (C (lam i) * Lagrange.basis Finset.univ lam i) =
              X * (C (w i * P.eval (lam i) /
                  fiveNodeNodalWeight lam i) *
                Lagrange.basis Finset.univ lam i) -
              C (w i * P.eval (lam i)) * D
            have hscale : C (w i * P.eval (lam i)) =
                C (w i * P.eval (lam i) /
                  fiveNodeNodalWeight lam i) *
                C (fiveNodeNodalWeight lam i) := by
              rw [← map_mul]
              congr 1
              field_simp [hc]
            change (X - C (lam i)) *
                Lagrange.basis Finset.univ lam i =
              C (fiveNodeNodalWeight lam i) * D at hbasis
            rw [hscale]
            rw [show
              (C (w i * P.eval (lam i) /
                    fiveNodeNodalWeight lam i) *
                  C (fiveNodeNodalWeight lam i)) * D =
                C (w i * P.eval (lam i) /
                    fiveNodeNodalWeight lam i) *
                  (C (fiveNodeNodalWeight lam i) * D) by ring,
              ← hbasis]
            ring

/-- The second-kind numerator of a polynomial. -/
def fiveNodeSecondKindNumerator
    (lam w : Fin 5 → ℝ) (P : ℝ[X]) : ℝ[X] :=
  P * fiveNodeStieltjesNumerator lam w -
    fiveNodeResidualNumerator lam w P

theorem fiveNodeSecondKindNumerator_X_sub_C_mul
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (a : ℝ) (P : ℝ[X]) :
    fiveNodeSecondKindNumerator lam w ((X - C a) * P) =
      (X - C a) * fiveNodeSecondKindNumerator lam w P +
        C (∑ i, w i * P.eval (lam i)) *
          Lagrange.nodal Finset.univ lam := by
  rw [show (X - C a) * P = X * P - C a * P by ring]
  unfold fiveNodeSecondKindNumerator
  rw [fiveNodeResidualNumerator_sub,
    fiveNodeResidualNumerator_X_mul hlam,
    fiveNodeResidualNumerator_C_mul]
  ring

theorem fiveNodeSecondKindNumerator_sub_C_mul
    (lam w : Fin 5 → ℝ) (P Q : ℝ[X]) (b : ℝ) :
    fiveNodeSecondKindNumerator lam w (P - C b * Q) =
      fiveNodeSecondKindNumerator lam w P -
        C b * fiveNodeSecondKindNumerator lam w Q := by
  unfold fiveNodeSecondKindNumerator
  rw [fiveNodeResidualNumerator_sub,
    fiveNodeResidualNumerator_C_mul]
  ring

theorem fiveNodeResidualNumerator_one_eq_stieltjes
    (lam w : Fin 5 → ℝ) :
    fiveNodeResidualNumerator lam w 1 =
      fiveNodeStieltjesNumerator lam w := by
  unfold fiveNodeResidualNumerator fiveNodeStieltjesNumerator
  congr 2
  funext i
  simp

@[simp]
theorem fiveNodeSecondKindNumerator_one
    (lam w : Fin 5 → ℝ) :
    fiveNodeSecondKindNumerator lam w 1 = 0 := by
  simp [fiveNodeSecondKindNumerator,
    fiveNodeResidualNumerator_one_eq_stieltjes]

/-- The finite Stieltjes definition of the second-kind quadratic agrees
with the quadratic generated by the last two monic three-term recurrences.
Only the zeroth moments are needed in the recurrence step. -/
theorem fiveNodeSecondKindPolynomial_eq_of_jacobiRecurrence
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {L R P : ℝ[X]} {a₀ a₁ a₂ b₁ b₂ : ℝ}
    (hmass : ∑ i, w i = 1)
    (hL : L = X - C a₀)
    (hR : R = (X - C a₁) * L - C b₁)
    (hP : P = (X - C a₂) * R - C b₂ * L)
    (hLzero : ∑ i, w i * L.eval (lam i) = 0)
    (hRzero : ∑ i, w i * R.eval (lam i) = 0) :
    fiveNodeSecondKindPolynomial lam w P =
      (X - C a₂) * (X - C a₁) - C b₂ := by
  let D := Lagrange.nodal Finset.univ lam
  have hNL : fiveNodeSecondKindNumerator lam w L = D := by
    rw [hL, show X - C a₀ = (X - C a₀) * 1 by simp,
      fiveNodeSecondKindNumerator_X_sub_C_mul hlam]
    simp [hmass, D]
  have hNR : fiveNodeSecondKindNumerator lam w R =
      D * (X - C a₁) := by
    rw [hR, show C b₁ = C b₁ * 1 by simp,
      fiveNodeSecondKindNumerator_sub_C_mul,
      fiveNodeSecondKindNumerator_X_sub_C_mul hlam,
      hNL, fiveNodeSecondKindNumerator_one, hLzero]
    simp only [map_zero, zero_mul, add_zero]
    ring
  have hNP : fiveNodeSecondKindNumerator lam w P =
      D * ((X - C a₂) * (X - C a₁) - C b₂) := by
    rw [hP, fiveNodeSecondKindNumerator_sub_C_mul,
      fiveNodeSecondKindNumerator_X_sub_C_mul hlam,
      hNR, hNL, hRzero]
    simp only [map_zero, zero_mul, add_zero]
    ring
  unfold fiveNodeSecondKindPolynomial
  change fiveNodeSecondKindNumerator lam w P /ₘ D = _
  rw [hNP]
  exact Polynomial.mul_divByMonic_cancel_left _ Lagrange.nodal_monic

/-! ## Exact finite Jacobi recurrences -/

/-- The first canonical monic orthogonal polynomial when the total mass is
one. -/
def oneStepWeightPolynomial (lam w : Fin 5 → ℝ) : ℝ[X] :=
  X - C (∑ i, w i * lam i)

theorem oneStepWeightPolynomial_isMonicOfDegree (lam w : Fin 5 → ℝ) :
    (oneStepWeightPolynomial lam w).IsMonicOfDegree 1 := by
  exact Polynomial.isMonicOfDegree_X_sub_one _

theorem oneStepWeightPolynomial_moment_zero
    {lam w : Fin 5 → ℝ} (hmass : ∑ i, w i = 1) :
    finitePolynomialMoment lam w (oneStepWeightPolynomial lam w) 0 = 0 := by
  unfold finitePolynomialMoment oneStepWeightPolynomial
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

/-- For a monic linear polynomial orthogonal to constants, its first moment
is its squared norm. -/
theorem finitePolynomialMoment_monicLinear_one_eq_energy
    {lam w : Fin 5 → ℝ} {L : ℝ[X]}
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
    _ = ∑ i, w i * L.eval (lam i) ^ 2 := by rw [hLzero]; ring

/-- A nonzero polynomial of degree below five has strictly positive squared
norm for positive weights on five distinct nodes. -/
theorem finitePolynomialEnergy_pos_of_positive_five
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {P : ℝ[X]} (hPne : P ≠ 0)
    (hPdeg : P.natDegree < 5) :
    0 < ∑ i, w i * P.eval (lam i) ^ 2 := by
  have hexists : ∃ i : Fin 5, P.eval (lam i) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdegree : P.degree < (5 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hPne]
      exact_mod_cast hPdeg
    have hzero := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (Finset.univ : Finset (Fin 5)) hlam.injOn hdegree
      (fun i _ ↦ hall i)
    exact hPne hzero
  obtain ⟨i, hi⟩ := hexists
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hw j).le (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ i,
      mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

/-- A constant polynomial with zero zeroth moment for a unit-mass measure is
zero. -/
theorem polynomial_eq_zero_of_natDegree_le_zero_of_unitMass_moment
    {lam w : Fin 5 → ℝ} {E : ℝ[X]}
    (hmass : ∑ i, w i = 1) (hEdeg : E.natDegree ≤ 0)
    (hEzero : finitePolynomialMoment lam w E 0 = 0) :
    E = 0 := by
  rw [Polynomial.eq_C_of_natDegree_le_zero hEdeg] at hEzero ⊢
  unfold finitePolynomialMoment at hEzero
  simp only [eval_C, pow_zero, mul_one] at hEzero
  rw [← Finset.sum_mul, hmass, one_mul] at hEzero
  simp [hEzero]

/-- Every affine polynomial orthogonal to constants is a scalar multiple of
the unit-mass monic orthogonal linear polynomial. -/
theorem affine_orthogonal_eq_coeff_one_mul_monicLinear
    {lam w : Fin 5 → ℝ} {L E : ℝ[X]}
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
    polynomial_eq_zero_of_natDegree_le_zero_of_unitMass_moment
      hmass hFdeg hFzero
  exact sub_eq_zero.mp hF

/-- The exact monic three-term recurrences for the canonical degree
one/two/three finite orthogonal polynomials.  The two off-diagonal squares
are exhibited as positive norm ratios. -/
theorem finitePositiveThreeStep_exists_jacobiRecurrence
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hdet2 : (finiteMomentGram 2 lam w).det ≠ 0)
    (hdet3 : (finiteMomentGram 3 lam w).det ≠ 0) :
    ∃ a₀ a₁ a₂ b₁ b₂ : ℝ,
      0 < b₁ ∧ 0 < b₂ ∧
      oneStepWeightPolynomial lam w = X - C a₀ ∧
      twoStepWeightPolynomial lam w =
        (X - C a₁) * oneStepWeightPolynomial lam w - C b₁ ∧
      threeStepWeightPolynomial lam w =
        (X - C a₂) * twoStepWeightPolynomial lam w -
          C b₂ * oneStepWeightPolynomial lam w ∧
      twoStepWeightPolynomialEnergy lam w = b₁ * b₂ := by
  let L := oneStepWeightPolynomial lam w
  let R := twoStepWeightPolynomial lam w
  let P := threeStepWeightPolynomial lam w
  let H₁ := ∑ i, w i * L.eval (lam i) ^ 2
  let H₂ := ∑ i, w i * R.eval (lam i) ^ 2
  have hL : L.IsMonicOfDegree 1 :=
    oneStepWeightPolynomial_isMonicOfDegree lam w
  have hR : R.IsMonicOfDegree 2 :=
    twoStepWeightPolynomial_isMonicOfDegree lam w
  have hP : P.IsMonicOfDegree 3 :=
    threeStepWeightPolynomial_isMonicOfDegree lam w
  have hL0 : finitePolynomialMoment lam w L 0 = 0 :=
    oneStepWeightPolynomial_moment_zero hmass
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
    exact finitePolynomialEnergy_pos_of_positive_five hlam hw hL.monic.ne_zero
      (by rw [hL.natDegree_eq]; omega)
  have hH₂ : 0 < H₂ := by
    exact finitePolynomialEnergy_pos_of_positive_five hlam hw hR.monic.ne_zero
      (by rw [hR.natDegree_eq]; omega)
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
              (X - C a₁).natDegree + L.natDegree :=
            Polynomial.natDegree_mul_le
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
  have hL1 : finitePolynomialMoment lam w L 1 = H₁ := by
    exact finitePolynomialMoment_monicLinear_one_eq_energy hL hL0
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
    apply polynomial_eq_zero_of_natDegree_le_zero_of_unitMass_moment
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
            (X - C a₂).natDegree + R.natDegree :=
          Polynomial.natDegree_mul_le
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
    affine_orthogonal_eq_coeff_one_mul_monicLinear
      hmass hL hL0 hEdeg hE0
  have hR2moment : finitePolynomialMoment lam w R 2 = H₂ := by
    exact finitePolynomialMoment_monicQuadratic_two_eq_energy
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

/-! ## The normalized chart -/

/-- A positive unit-mass five-node measure whose cubic second-kind
polynomial is `X (X-1)` has exactly the positive Jacobi chart. -/
theorem finitePositiveThreeStep_exists_normalizedJacobiChart
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hdet2 : (finiteMomentGram 2 lam w).det ≠ 0)
    (hdet3 : (finiteMomentGram 3 lam w).det ≠ 0)
    (hsecond : fiveNodeSecondKindPolynomial lam w
        (threeStepWeightPolynomial lam w) =
      fiveNodeNormalizedSecondKind) :
    ∃ a b c : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      threeStepWeightPolynomial lam w =
        fiveNodeNormalizedPhaseCubic a b c ∧
      twoStepWeightPolynomial lam w =
        fiveNodeNormalizedPrecedingQuadratic a b c ∧
      twoStepWeightPolynomialEnergy lam w =
        fiveNodeNormalizedPrecedingNorm b c := by
  obtain ⟨a₀, a₁, a₂, b₁, b₂, hb₁, hb₂, hL, hR, hP, hH⟩ :=
    finitePositiveThreeStep_exists_jacobiRecurrence
      hlam hw hmass hdet2 hdet3
  have hLzero : ∑ i,
      w i * (oneStepWeightPolynomial lam w).eval (lam i) = 0 := by
    simpa [finitePolynomialMoment] using
      oneStepWeightPolynomial_moment_zero hmass
  have hRzero : ∑ i,
      w i * (twoStepWeightPolynomial lam w).eval (lam i) = 0 := by
    simpa [finitePolynomialMoment] using
      twoStepWeightPolynomial_orthogonal lam w hdet2 (0 : Fin 2)
  have hKrec := fiveNodeSecondKindPolynomial_eq_of_jacobiRecurrence
    hlam hmass hL hR hP hLzero hRzero
  have hK :
      (X - C a₂) * (X - C a₁) - C b₂ =
        fiveNodeNormalizedSecondKind := by
    rw [← hsecond]
    exact hKrec.symm
  have hcoeff1 := congrArg (fun S : ℝ[X] ↦ S.coeff 1) hK
  have hcoeff0 := congrArg (fun S : ℝ[X] ↦ S.coeff 0) hK
  simp only [fiveNodeNormalizedSecondKind] at hcoeff1 hcoeff0
  norm_num [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Polynomial.coeff_X] at hcoeff1 hcoeff0
  have haSum : a₁ + a₂ = 1 := by linarith
  have ha₁eq : a₁ = 1 - a₂ := by linarith
  have hb₂eq : b₂ = a₂ * (1 - a₂) := by
    rw [ha₁eq] at hcoeff0
    linarith
  have ha₂pos : 0 < a₂ := by
    rw [hb₂eq] at hb₂
    nlinarith
  have ha₂lt : a₂ < 1 := by
    rw [hb₂eq] at hb₂
    nlinarith
  have hRchart : twoStepWeightPolynomial lam w =
      fiveNodeNormalizedPrecedingQuadratic a₀ b₁ a₂ := by
    rw [hR, hL]
    dsimp [fiveNodeNormalizedPrecedingQuadratic]
    rw [show 1 - a₂ = a₁ by linarith [haSum]]
  have hPchart : threeStepWeightPolynomial lam w =
      fiveNodeNormalizedPhaseCubic a₀ b₁ a₂ := by
    rw [hP, hR, hL]
    dsimp [fiveNodeNormalizedPhaseCubic]
    have hK' :
        (X - C a₂) * (X - C a₁) - C b₂ =
          fiveNodeNormalizedSecondKind := hK
    calc
      (X - C a₂) * ((X - C a₁) * (X - C a₀) - C b₁) -
          C b₂ * (X - C a₀) =
        (X - C a₀) *
            ((X - C a₂) * (X - C a₁) - C b₂) -
          C b₁ * (X - C a₂) := by ring
      _ = (X - C a₀) * fiveNodeNormalizedSecondKind -
          C b₁ * (X - C a₂) := by rw [hK']
  have hHchart : twoStepWeightPolynomialEnergy lam w =
      fiveNodeNormalizedPrecedingNorm b₁ a₂ := by
    rw [hH, hb₂eq]
    simp [fiveNodeNormalizedPrecedingNorm]
    ring
  exact ⟨a₀, b₁, a₂, hb₁, ha₂pos, ha₂lt,
    hPchart, hRchart, hHchart⟩

/-! ## The normalized partner phase -/

/-- The probability measure at the partner phase. -/
def threeStepNormalizedPartnerWeight
    (lam w : Fin 5 → ℝ) (C0 : ℝ) : Fin 5 → ℝ := fun i ↦
  threeStepUnnormalizedNextWeight lam w i / C0

theorem finiteMomentGram_two_det_ne_zero_of_positive_five
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) :
    (finiteMomentGram 2 lam w).det ≠ 0 := by
  let node : Fin 2 → Fin 5 := Fin.castAdd 3
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
  · exact hlam.comp (Fin.castAdd_injective 2 3)
  · exact fun i ↦ (hw i).le
  · exact fun j ↦ hw (node j)

theorem finiteMomentGram_three_det_ne_zero_of_positive_five
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) :
    (finiteMomentGram 3 lam w).det ≠ 0 := by
  let node : Fin 3 → Fin 5 := Fin.castAdd 2
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
  · exact hlam.comp (Fin.castAdd_injective 3 2)
  · exact fun i ↦ (hw i).le
  · exact fun j ↦ hw (node j)

theorem threeStepNormalizedPartnerWeight_pos
    {lam w : Fin 5 → ℝ} {C0 : ℝ}
    (hw : ∀ i, 0 < w i) (hC0 : 0 < C0)
    (hPne : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0) :
    ∀ i, 0 < threeStepNormalizedPartnerWeight lam w C0 i := by
  intro i
  exact div_pos
    (mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))) hC0

theorem threeStepWeightPolynomial_normalizedPartner_eq_raw
    {lam w : Fin 5 → ℝ} {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hdetNorm : (finiteMomentGram 3 lam
      (threeStepNormalizedPartnerWeight lam w C0)).det ≠ 0) :
    threeStepWeightPolynomial lam
        (threeStepNormalizedPartnerWeight lam w C0) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) := by
  symm
  apply eq_threeStepWeightPolynomial_of_monic_orthogonal hdetNorm
    (threeStepWeightPolynomial_isMonicOfDegree _ _)
  intro j
  have hraw : finitePolynomialMoment lam
      (threeStepUnnormalizedNextWeight lam w)
      (threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w)) (j : ℕ) = 0 := by
    simpa [finitePolynomialMoment, threeStepWeightPolynomial_eval,
      threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam
        (threeStepUnnormalizedNextWeight lam w) hdetRaw j
  calc
    finitePolynomialMoment lam
        (threeStepNormalizedPartnerWeight lam w C0)
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)) (j : ℕ) =
      (1 / C0) * finitePolynomialMoment lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)) (j : ℕ) := by
        unfold finitePolynomialMoment threeStepNormalizedPartnerWeight
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hC0]
    _ = 0 := by rw [hraw, mul_zero]

theorem threeStepNormalizedPartnerKernel_moment
    {lam w : Fin 5 → ℝ} {C0 h : ℝ}
    (hC0 : C0 ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (j : Fin 3) :
    finitePolynomialMoment lam
        (threeStepNormalizedPartnerWeight lam w C0)
        (threeStepNormalizedPartnerReproducingKernel lam w C0 h) (j : ℕ) =
      h ^ (j : ℕ) := by
  have hraw := threeStepReproducingKernelPolynomial_moment lam
    (threeStepUnnormalizedNextWeight lam w) h hdetRaw j
  calc
    finitePolynomialMoment lam
        (threeStepNormalizedPartnerWeight lam w C0)
        (threeStepNormalizedPartnerReproducingKernel lam w C0 h) (j : ℕ) =
      finitePolynomialMoment lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepReproducingKernelPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) h) (j : ℕ) := by
        unfold finitePolynomialMoment threeStepNormalizedPartnerWeight
          threeStepNormalizedPartnerReproducingKernel
        simp only [eval_mul, eval_C]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hC0]
    _ = h ^ (j : ℕ) := hraw

/-- Orbit normalized fixed-pair package. Positivity constructs both
charts; finite moment algebra supplies both cross-multiplied CD
identities; and the divisor is identified with the monic nodal quintic.

The scalar hypothesis on the unnormalized partner mass merely records its
definition as `C0` before division to a probability measure. -/
theorem fiveNodePositiveNormalizedFixedPair_exists_jacobiKernelData
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {C0 alpha h : ℝ}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hC0 : 0 < C0)
    (hrawMass : ∑ i, threeStepUnnormalizedNextWeight lam w i = C0)
    (hfactor :
      threeStepWeightPolynomial lam w *
            threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hsecondP : fiveNodeSecondKindPolynomial lam w
        (threeStepWeightPolynomial lam w) =
      fiveNodeNormalizedSecondKind)
    (hsecondQ : fiveNodeSecondKindPolynomial lam
        (threeStepNormalizedPartnerWeight lam w C0)
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)) =
      fiveNodeNormalizedSecondKind) :
    ∃ a b c A B f : ℝ,
      0 < b ∧ 0 < c ∧ c < 1 ∧
      0 < B ∧ 0 < f ∧ f < 1 ∧
      threeStepWeightPolynomial lam w =
        fiveNodeNormalizedPhaseCubic a b c ∧
      threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) =
        fiveNodeNormalizedPhaseCubic A B f ∧
      twoStepWeightPolynomial lam w =
        fiveNodeNormalizedPrecedingQuadratic a b c ∧
      twoStepWeightPolynomialEnergy lam w =
        fiveNodeNormalizedPrecedingNorm b c ∧
      C (fiveNodeNormalizedPrecedingNorm b c) * (X - C h) *
          threeStepReproducingKernelPolynomial lam w h =
        threeStepWeightPolynomial lam w *
            C ((fiveNodeNormalizedPrecedingQuadratic a b c).eval h) -
          fiveNodeNormalizedPrecedingQuadratic a b c *
            C ((threeStepWeightPolynomial lam w).eval h) ∧
      C (fiveNodeNormalizedPrecedingNorm B f) * (X - C h) *
          threeStepNormalizedPartnerReproducingKernel lam w C0 h =
        threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w) *
            C ((fiveNodeNormalizedPrecedingQuadratic A B f).eval h) -
          fiveNodeNormalizedPrecedingQuadratic A B f *
            C ((threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)).eval h) ∧
      (Lagrange.nodal Finset.univ lam).IsMonicOfDegree 5 := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let wQ := threeStepNormalizedPartnerWeight lam w C0
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam raw
  have hprod : ∀ i, P.eval (lam i) * Q.eval (lam i) = C0 := by
    simpa [P, Q, raw] using
      fiveNode_product_at_nodes_of_completedFactor hfactor
  have hPne : ∀ i, P.eval (lam i) ≠ 0 := by
    intro i hz
    have hi := hprod i
    rw [hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hwQ : ∀ i, 0 < wQ i := by
    simpa [wQ, P] using
      threeStepNormalizedPartnerWeight_pos hw hC0 hPne
  have hmassQ : ∑ i, wQ i = 1 := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    rw [← Finset.sum_div, hrawMass]
    exact div_self hC0.ne'
  have hdetP2 := finiteMomentGram_two_det_ne_zero_of_positive_five hlam hw
  have hdetP3 := finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hdetQ2 := finiteMomentGram_two_det_ne_zero_of_positive_five hlam hwQ
  have hdetQ3 := finiteMomentGram_three_det_ne_zero_of_positive_five hlam hwQ
  have hrawPos : ∀ i, 0 < raw i := by
    intro i
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetRaw3 := finiteMomentGram_three_det_ne_zero_of_positive_five
    hlam hrawPos
  have hQeq : threeStepWeightPolynomial lam wQ = Q := by
    exact threeStepWeightPolynomial_normalizedPartner_eq_raw
      hC0.ne' hdetRaw3 hdetQ3
  obtain ⟨a, b, c, hb, hc, hc1, hPchart, hRPchart, hHPchart⟩ :=
    finitePositiveThreeStep_exists_normalizedJacobiChart
      hlam hw hmass hdetP2 hdetP3 hsecondP
  have hsecondQ' : fiveNodeSecondKindPolynomial lam wQ
      (threeStepWeightPolynomial lam wQ) = fiveNodeNormalizedSecondKind := by
    rw [hQeq]
    simpa [wQ, Q, raw] using hsecondQ
  obtain ⟨A, B, f, hB, hf, hf1, hQchartNorm, hRQchart, hHQchart⟩ :=
    finitePositiveThreeStep_exists_normalizedJacobiChart
      hlam hwQ hmassQ hdetQ2 hdetQ3 hsecondQ'
  have hQchart : Q = fiveNodeNormalizedPhaseCubic A B f := by
    rw [← hQeq]
    exact hQchartNorm
  have hCDP := threeStepWeightPolynomial_christoffelDarboux
    lam w h hdetP3 hdetP2
  have hCDP' :
      C (fiveNodeNormalizedPrecedingNorm b c) * (X - C h) *
          threeStepReproducingKernelPolynomial lam w h =
        threeStepWeightPolynomial lam w *
            C ((fiveNodeNormalizedPrecedingQuadratic a b c).eval h) -
          fiveNodeNormalizedPrecedingQuadratic a b c *
            C ((threeStepWeightPolynomial lam w).eval h) := by
    simpa [hRPchart, hHPchart] using hCDP
  let kQ := threeStepNormalizedPartnerReproducingKernel lam w C0 h
  have hkQdeg : kQ.natDegree ≤ 2 := by
    dsimp [kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two lam raw h)
  have hQorth : ∀ j : Fin 3,
      finitePolynomialMoment lam wQ
        (threeStepWeightPolynomial lam wQ) (j : ℕ) = 0 := by
    intro j
    simpa [finitePolynomialMoment, threeStepWeightPolynomial_eval,
      threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam wQ hdetQ3 j
  have hRQorth : ∀ j : Fin 2,
      finitePolynomialMoment lam wQ
        (twoStepWeightPolynomial lam wQ) (j : ℕ) = 0 :=
    twoStepWeightPolynomial_orthogonal lam wQ hdetQ2
  have hCDQraw := finite_threeStep_christoffelDarboux
    hdetQ3
    (threeStepWeightPolynomial_isMonicOfDegree lam wQ)
    (twoStepWeightPolynomial_isMonicOfDegree lam wQ)
    hkQdeg hQorth hRQorth
    (threeStepNormalizedPartnerKernel_moment hC0.ne' hdetRaw3)
    (H := twoStepWeightPolynomialEnergy lam wQ)
    (h := h) rfl
  have hCDQ' :
      C (fiveNodeNormalizedPrecedingNorm B f) * (X - C h) *
          threeStepNormalizedPartnerReproducingKernel lam w C0 h =
        Q * C ((fiveNodeNormalizedPrecedingQuadratic A B f).eval h) -
          fiveNodeNormalizedPrecedingQuadratic A B f * C (Q.eval h) := by
    simpa [kQ, hQeq, hRQchart, hHQchart] using hCDQraw
  have hD : (Lagrange.nodal Finset.univ lam).IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [Lagrange.natDegree_nodal]
  refine ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
    hPchart, ?_, hRPchart, hHPchart, hCDP', ?_, hD⟩
  · simpa [Q, raw] using hQchart
  · simpa [Q, raw] using hCDQ'

end

end ProofProject
