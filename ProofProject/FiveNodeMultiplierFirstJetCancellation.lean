module

public import ProofProject.FiveNodeCompletionMultiplierChartBridge
public import ProofProject.FiveNodeCompletionConfluentRawData
public import ProofProject.GeneralSquaredWeightOrbit
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section


/-!
# Exact cancellation in the five-node multiplier first jet

This file proves the algebraic part of directly in the
collision-safe coefficient chart. The first variation of the product of
the two monic cubics is a polynomial of degree at most five. Ordinary
Lagrange interpolation, or its confluent Hermite version, therefore
cancels every retained-node contribution from the signed multiplier jet.

No asymptotic estimate is used here. In particular, these identities are
valid at retained-weight endpoints and when the missing completion root
collides with a retained node.
-/

namespace ProofProject

noncomputable section

open Polynomial
open Filter
open scoped BigOperators Topology

/-- The chart line is the ordinary affine line in the product coefficient
space.  This bridge lets the quadratic Fréchet remainder use the explicit
one-variable derivative computed below. -/
theorem fderiv_fiveNodeCoefficientMultiplierLogSum_apply_eq_deriv_line
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ)
    (p dp : FiveNodeMultiplierCoefficientPoint)
    (hregular : FiveNodeCoefficientMultiplierRegular node p) :
    fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p dp =
      deriv
        (fun s : ℝ ↦
          fiveNodeCoefficientMultiplierLogSum node weight
            (fiveNodeMultiplierCoefficientLine p dp s)) 0 := by
  have hF : DifferentiableAt ℝ
      (fiveNodeCoefficientMultiplierLogSum node weight) p :=
    (contDiffAt_fiveNodeCoefficientMultiplierLogSum
      node weight hregular).differentiableAt (by norm_num)
  have heq : fiveNodeMultiplierCoefficientLine p dp =
      fun s : ℝ ↦ p + s • dp := by
    funext s
    apply Prod.ext
    · apply Prod.ext
      · funext j
        rfl
      · funext j
        rfl
    · rfl
  calc
    fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p dp =
        lineDeriv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p dp :=
      (hF.lineDeriv_eq_fderiv (v := dp)).symm
    _ = deriv
        (fun s : ℝ ↦ fiveNodeCoefficientMultiplierLogSum node weight
          (fiveNodeMultiplierCoefficientLine p dp s)) 0 := by
      unfold lineDeriv
      rw [heq]

/-- Pointwise quadratic Taylor control, specialized to any convergent
coefficient sequence and expressed using the explicit affine-line jet. -/
theorem eventually_fiveNodeCoefficientMultiplierLogSum_quadratic_remainder
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ)
    (p : FiveNodeMultiplierCoefficientPoint)
    (hregular : FiveNodeCoefficientMultiplierRegular node p)
    (q : ℕ → FiveNodeMultiplierCoefficientPoint)
    (hq : Tendsto q atTop (nhds p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖fiveNodeCoefficientMultiplierLogSum node weight (q n) -
          fiveNodeCoefficientMultiplierLogSum node weight p -
        deriv
          (fun s : ℝ ↦
            fiveNodeCoefficientMultiplierLogSum node weight
              (fiveNodeMultiplierCoefficientLine p (q n - p) s)) 0‖ ≤
        C * ‖q n - p‖ ^ 2 := by
  obtain ⟨C, r, hC, hr, hrem⟩ :=
    exists_fiveNodeCoefficientMultiplierLogSum_quadratic_remainder
      node weight hregular
  have hp : Tendsto (fun _ : ℕ ↦ p) atTop (nhds p) :=
    tendsto_const_nhds
  have hnorm : Tendsto (fun n ↦ ‖q n - p‖) atTop (nhds 0) := by
    simpa using (hq.sub hp).norm
  have hsmall : ∀ᶠ n in atTop, ‖q n - p‖ < r :=
    hnorm.eventually (eventually_lt_nhds hr)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall] with n hn
  have hnrem := hrem (q n) hn
  rw [fderiv_fiveNodeCoefficientMultiplierLogSum_apply_eq_deriv_line
    node weight p (q n - p) hregular] at hnrem
  exact hnrem

/-- A signed chart whose five retained products are `+H` and whose last
product is `-H` is regular, and its base logarithmic sum vanishes exactly. -/
theorem fiveNodeCoefficientMultiplierLogSum_snoc_zero_of_signedProducts
    (mu : Fin 5 → ℝ) (h H : ℝ) (a b : Fin 3 → ℝ)
    (beta : Fin 5 → ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H) :
    FiveNodeCoefficientMultiplierRegular
        (Fin.snoc mu h) ((a, b), H) ∧
      fiveNodeCoefficientMultiplierLogSum
        (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) ((a, b), H) = 0 := by
  have hregular : FiveNodeCoefficientMultiplierRegular
      (Fin.snoc mu h) ((a, b), H) := by
    refine ⟨hH, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          intro hz
          rw [hz, zero_mul] at hexternal
          exact hH (neg_eq_zero.mp hexternal.symm)
      | cast i =>
          simp only [Fin.snoc_castSucc]
          intro hz
          have hi := hcore i
          rw [hz, zero_mul] at hi
          exact hH hi.symm
    · intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          intro hz
          rw [hz, mul_zero] at hexternal
          exact hH (neg_eq_zero.mp hexternal.symm)
      | cast i =>
          simp only [Fin.snoc_castSucc]
          intro hz
          have hi := hcore i
          rw [hz, mul_zero] at hi
          exact hH hi.symm
  refine ⟨hregular, ?_⟩
  rw [fiveNodeCoefficientMultiplierLogSum_snoc]
  have hcoreMultiplier (i : Fin 5) :
      fiveNodeCoefficientMultiplier (mu i) ((a, b), H) = 1 := by
    unfold fiveNodeCoefficientMultiplier
    rw [hcore i]
    exact div_self hH
  have hexternalMultiplier :
      fiveNodeCoefficientMultiplier h ((a, b), H) = -1 := by
    unfold fiveNodeCoefficientMultiplier
    rw [hexternal]
    field_simp [hH]
  rw [hexternalMultiplier]
  simp_rw [hcoreMultiplier]
  simp

/-- The polynomial represented by a variation of the three lower
coefficients of a monic cubic. -/
def monicCubicLowerVariationPolynomial (d : Fin 3 → ℝ) : ℝ[X] :=
  ∑ j : Fin 3, C (d j) * X ^ (j : ℕ)

@[simp]
theorem monicCubicLowerVariationPolynomial_eval
    (d : Fin 3 → ℝ) (t : ℝ) :
    (monicCubicLowerVariationPolynomial d).eval t =
      monicCubicLowerVariationEval d t := by
  simp [monicCubicLowerVariationPolynomial,
    monicCubicLowerVariationEval, Fin.sum_univ_succ]
  ring

theorem monicCubicLowerVariationPolynomial_natDegree_le
    (d : Fin 3 → ℝ) :
    (monicCubicLowerVariationPolynomial d).natDegree ≤ 2 := by
  unfold monicCubicLowerVariationPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j _hj
  exact (natDegree_C_mul_X_pow_le (d j) (j : ℕ)).trans (by omega)

/-- First variation of `P Q - C` in lower-cubic-coefficient and scale
coordinates. -/
def fiveNodeCoefficientProductFirstVariationPolynomial
    (a b da db : Fin 3 → ℝ) (dx : ℝ) : ℝ[X] :=
  monicCubicLowerVariationPolynomial da * generalMonicPolynomial 3 b +
      generalMonicPolynomial 3 a * monicCubicLowerVariationPolynomial db -
    C dx

@[simp]
theorem fiveNodeCoefficientProductFirstVariationPolynomial_eval
    (a b da db : Fin 3 → ℝ) (dx t : ℝ) :
    (fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx).eval t =
      monicCubicLowerVariationEval da t *
          monicCubicCoefficientEval b t +
        monicCubicCoefficientEval a t *
          monicCubicLowerVariationEval db t - dx := by
  simp [fiveNodeCoefficientProductFirstVariationPolynomial,
    monicCubicCoefficientEval_eq_generalMonicEval]

theorem fiveNodeCoefficientProductFirstVariationPolynomial_degree_lt_six
    (a b da db : Fin 3 → ℝ) (dx : ℝ) :
    (fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx).degree <
      (6 : WithBot ℕ) := by
  let f := fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx
  have hda : (monicCubicLowerVariationPolynomial da).natDegree ≤ 2 :=
    monicCubicLowerVariationPolynomial_natDegree_le da
  have hdb : (monicCubicLowerVariationPolynomial db).natDegree ≤ 2 :=
    monicCubicLowerVariationPolynomial_natDegree_le db
  have ha : (generalMonicPolynomial 3 a).natDegree ≤ 3 :=
    generalMonicPolynomial_natDegree_le 3 a
  have hb : (generalMonicPolynomial 3 b).natDegree ≤ 3 :=
    generalMonicPolynomial_natDegree_le 3 b
  have hleft :
      (monicCubicLowerVariationPolynomial da *
        generalMonicPolynomial 3 b).natDegree ≤ 5 := by
    exact natDegree_mul_le.trans (by omega)
  have hright :
      (generalMonicPolynomial 3 a *
        monicCubicLowerVariationPolynomial db).natDegree ≤ 5 := by
    exact natDegree_mul_le.trans (by omega)
  have hnat : f.natDegree ≤ 5 := by
    dsimp only [f, fiveNodeCoefficientProductFirstVariationPolynomial]
    exact (natDegree_sub_le _ _).trans
      (max_le
        ((natDegree_add_le _ _).trans (max_le hleft hright))
        (by simp))
  change f.degree < (6 : WithBot ℕ)
  by_cases hf : f = 0
  · rw [hf, degree_zero]
    exact WithBot.bot_lt_coe 6
  · have hnatlt : f.natDegree < 6 := lt_of_le_of_lt hnat (by norm_num)
    exact (natDegree_lt_iff_degree_lt hf).mp hnatlt

/-- The scalar cancellation for the return map. The hypotheses are exactly the
five `+H` retained product identities, the one `-H` neutral identity, and
degree-five interpolation with the missing root. -/
theorem fiveNode_distinct_multiplierFirstJet_sum_eq
    (mu : Fin 5 → ℝ) (alpha h H dx : ℝ)
    (a b da db : Fin 3 → ℝ) (beta : Fin 5 → ℝ)
    (betaAlpha : ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H)
    (hinterp : FiveNodeCompletionDistinctInterpolation
      mu alpha h beta betaAlpha) :
    2 * ((∑ i : Fin 5, beta i *
        (monicCubicLowerVariationEval da (mu i) /
              monicCubicCoefficientEval a (mu i) +
            monicCubicLowerVariationEval db (mu i) /
              monicCubicCoefficientEval b (mu i) -
            dx / H)) +
        (monicCubicLowerVariationEval da h /
              monicCubicCoefficientEval a h +
            monicCubicLowerVariationEval db h /
              monicCubicCoefficientEval b h -
            dx / H)) =
      -4 * dx / H - 2 * betaAlpha / H *
        (monicCubicLowerVariationEval da alpha *
              monicCubicCoefficientEval b alpha +
            monicCubicCoefficientEval a alpha *
              monicCubicLowerVariationEval db alpha - dx) := by
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx
  have hdegree : dD.degree < (6 : WithBot ℕ) :=
    fiveNodeCoefficientProductFirstVariationPolynomial_degree_lt_six
      a b da db dx
  have hinterpD := hinterp dD hdegree
  have hdDeval (t : ℝ) : dD.eval t =
      monicCubicLowerVariationEval da t *
          monicCubicCoefficientEval b t +
        monicCubicCoefficientEval a t *
          monicCubicLowerVariationEval db t - dx := by
    simp [dD]
  have hcoreP (i : Fin 5) : monicCubicCoefficientEval a (mu i) ≠ 0 := by
    intro hz
    have := hcore i
    rw [hz, zero_mul] at this
    exact hH this.symm
  have hcoreQ (i : Fin 5) : monicCubicCoefficientEval b (mu i) ≠ 0 := by
    intro hz
    have := hcore i
    rw [hz, mul_zero] at this
    exact hH this.symm
  have hextP : monicCubicCoefficientEval a h ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hexternal
    exact hH (neg_eq_zero.mp hexternal.symm)
  have hextQ : monicCubicCoefficientEval b h ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hexternal
    exact hH (neg_eq_zero.mp hexternal.symm)
  have hcoreTerm (i : Fin 5) :
      monicCubicLowerVariationEval da (mu i) /
            monicCubicCoefficientEval a (mu i) +
          monicCubicLowerVariationEval db (mu i) /
            monicCubicCoefficientEval b (mu i) - dx / H =
        dD.eval (mu i) / H := by
    rw [hdDeval]
    field_simp [hcoreP i, hcoreQ i, hH]
    rw [hcore i]
    ring
  have hexternalTerm :
      monicCubicLowerVariationEval da h /
            monicCubicCoefficientEval a h +
          monicCubicLowerVariationEval db h /
            monicCubicCoefficientEval b h - dx / H =
        -dD.eval h / H - 2 * dx / H := by
    rw [hdDeval]
    field_simp [hextP, hextQ, hH]
    rw [hexternal]
    ring
  simp_rw [hcoreTerm]
  rw [hexternalTerm]
  have hsumDiv :
      ∑ i : Fin 5, beta i * (dD.eval (mu i) / H) =
        (∑ i : Fin 5, beta i * dD.eval (mu i)) / H := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hdDeval alpha]
  rw [hsumDiv, hinterpD]
  field_simp [hH]
  ring

/-- Five-node estimates in the coefficient chart: the derivative of the signed
multiplier sum is the missing-root first variation after all retained-node
terms cancel. -/
theorem deriv_fiveNodeCoefficientMultiplierLogSum_line_distinct
    (mu : Fin 5 → ℝ) (alpha h H dx : ℝ)
    (a b da db : Fin 3 → ℝ) (beta : Fin 5 → ℝ)
    (betaAlpha : ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H)
    (hinterp : FiveNodeCompletionDistinctInterpolation
      mu alpha h beta betaAlpha) :
    deriv
      (fun s : ℝ ↦
        fiveNodeCoefficientMultiplierLogSum
          (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ))
          (fiveNodeMultiplierCoefficientLine ((a, b), H) ((da, db), dx) s))
      0 =
      -4 * dx / H - 2 * betaAlpha / H *
        (monicCubicLowerVariationEval da alpha *
              monicCubicCoefficientEval b alpha +
            monicCubicCoefficientEval a alpha *
              monicCubicLowerVariationEval db alpha - dx) := by
  have hregular : FiveNodeCoefficientMultiplierRegular
      (Fin.snoc mu h) ((a, b), H) := by
    refine ⟨hH, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          intro hz
          rw [hz, zero_mul] at hexternal
          exact hH (neg_eq_zero.mp hexternal.symm)
      | cast i =>
          simp only [Fin.snoc_castSucc]
          intro hz
          have hi := hcore i
          rw [hz, zero_mul] at hi
          exact hH hi.symm
    · intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          intro hz
          rw [hz, mul_zero] at hexternal
          exact hH (neg_eq_zero.mp hexternal.symm)
      | cast i =>
          simp only [Fin.snoc_castSucc]
          intro hz
          have hi := hcore i
          rw [hz, mul_zero] at hi
          exact hH hi.symm
  rw [deriv_fiveNodeCoefficientMultiplierLogSum_line
    (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) ((a, b), H) ((da, db), dx)
      hregular]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  exact fiveNode_distinct_multiplierFirstJet_sum_eq
    mu alpha h H dx a b da db beta betaAlpha hH hcore hexternal hinterp

/-- The scalar cancellation for the return map. In the confluent branch the
sixth interpolation datum is the derivative of the product variation at
the double root. -/
theorem fiveNode_confluent_multiplierFirstJet_sum_eq
    (mu : Fin 5 → ℝ) (c h H dx : ℝ)
    (a b da db : Fin 3 → ℝ) (beta : Fin 5 → ℝ)
    (kappa : ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H)
    (hinterp : FiveNodeCompletionConfluentInterpolation
      mu c h beta kappa) :
    2 * ((∑ i : Fin 5, beta i *
        (monicCubicLowerVariationEval da (mu i) /
              monicCubicCoefficientEval a (mu i) +
            monicCubicLowerVariationEval db (mu i) /
              monicCubicCoefficientEval b (mu i) -
            dx / H)) +
        (monicCubicLowerVariationEval da h /
              monicCubicCoefficientEval a h +
            monicCubicLowerVariationEval db h /
              monicCubicCoefficientEval b h -
            dx / H)) =
      -4 * dx / H - 2 * kappa / H *
        (fiveNodeCoefficientProductFirstVariationPolynomial
          a b da db dx).derivative.eval c := by
  let dD := fiveNodeCoefficientProductFirstVariationPolynomial a b da db dx
  have hdegree : dD.degree < (6 : WithBot ℕ) :=
    fiveNodeCoefficientProductFirstVariationPolynomial_degree_lt_six
      a b da db dx
  have hinterpD := hinterp dD hdegree
  have hdDeval (t : ℝ) : dD.eval t =
      monicCubicLowerVariationEval da t *
          monicCubicCoefficientEval b t +
        monicCubicCoefficientEval a t *
          monicCubicLowerVariationEval db t - dx := by
    simp [dD]
  have hcoreP (i : Fin 5) : monicCubicCoefficientEval a (mu i) ≠ 0 := by
    intro hz
    have hi := hcore i
    rw [hz, zero_mul] at hi
    exact hH hi.symm
  have hcoreQ (i : Fin 5) : monicCubicCoefficientEval b (mu i) ≠ 0 := by
    intro hz
    have hi := hcore i
    rw [hz, mul_zero] at hi
    exact hH hi.symm
  have hextP : monicCubicCoefficientEval a h ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hexternal
    exact hH (neg_eq_zero.mp hexternal.symm)
  have hextQ : monicCubicCoefficientEval b h ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hexternal
    exact hH (neg_eq_zero.mp hexternal.symm)
  have hcoreTerm (i : Fin 5) :
      monicCubicLowerVariationEval da (mu i) /
            monicCubicCoefficientEval a (mu i) +
          monicCubicLowerVariationEval db (mu i) /
            monicCubicCoefficientEval b (mu i) - dx / H =
        dD.eval (mu i) / H := by
    rw [hdDeval]
    field_simp [hcoreP i, hcoreQ i, hH]
    rw [hcore i]
    ring
  have hexternalTerm :
      monicCubicLowerVariationEval da h /
            monicCubicCoefficientEval a h +
          monicCubicLowerVariationEval db h /
            monicCubicCoefficientEval b h - dx / H =
        -dD.eval h / H - 2 * dx / H := by
    rw [hdDeval]
    field_simp [hextP, hextQ, hH]
    rw [hexternal]
    ring
  simp_rw [hcoreTerm]
  rw [hexternalTerm]
  have hsumDiv :
      ∑ i : Fin 5, beta i * (dD.eval (mu i) / H) =
        (∑ i : Fin 5, beta i * dD.eval (mu i)) / H := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change
    2 * ((∑ i : Fin 5, beta i * (dD.eval (mu i) / H)) +
      (-dD.eval h / H - 2 * dx / H)) =
      -4 * dx / H - 2 * kappa / H * dD.derivative.eval c
  rw [hsumDiv, hinterpD]
  field_simp [hH]
  ring

/-- Five-node estimates in the coefficient chart. -/
theorem deriv_fiveNodeCoefficientMultiplierLogSum_line_confluent
    (mu : Fin 5 → ℝ) (c h H dx : ℝ)
    (a b da db : Fin 3 → ℝ) (beta : Fin 5 → ℝ)
    (kappa : ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H)
    (hinterp : FiveNodeCompletionConfluentInterpolation
      mu c h beta kappa) :
    deriv
      (fun s : ℝ ↦
        fiveNodeCoefficientMultiplierLogSum
          (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ))
          (fiveNodeMultiplierCoefficientLine ((a, b), H) ((da, db), dx) s))
      0 =
      -4 * dx / H - 2 * kappa / H *
        (fiveNodeCoefficientProductFirstVariationPolynomial
          a b da db dx).derivative.eval c := by
  have hregular : FiveNodeCoefficientMultiplierRegular
      (Fin.snoc mu h) ((a, b), H) := by
    refine ⟨hH, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          intro hz
          rw [hz, zero_mul] at hexternal
          exact hH (neg_eq_zero.mp hexternal.symm)
      | cast i =>
          simp only [Fin.snoc_castSucc]
          intro hz
          have hi := hcore i
          rw [hz, zero_mul] at hi
          exact hH hi.symm
    · intro i
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          intro hz
          rw [hz, mul_zero] at hexternal
          exact hH (neg_eq_zero.mp hexternal.symm)
      | cast i =>
          simp only [Fin.snoc_castSucc]
          intro hz
          have hi := hcore i
          rw [hz, mul_zero] at hi
          exact hH hi.symm
  rw [deriv_fiveNodeCoefficientMultiplierLogSum_line
    (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) ((a, b), H) ((da, db), dx)
      hregular]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  exact fiveNode_confluent_multiplierFirstJet_sum_eq
    mu c h H dx a b da db beta kappa hH hcore hexternal hinterp

/-! ## Quadratic expansions with the exact cancelled first jet -/

/-- Multiplier expansion with one reusable quadratic constant along an arbitrary
coefficient sequence converging to the signed fixed pair. -/
theorem eventually_fiveNode_distinct_multiplierExpansion
    (mu : Fin 5 → ℝ) (alpha h H : ℝ)
    (a b : Fin 3 → ℝ) (beta : Fin 5 → ℝ) (betaAlpha : ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H)
    (hinterp : FiveNodeCompletionDistinctInterpolation
      mu alpha h beta betaAlpha)
    (q : ℕ → FiveNodeMultiplierCoefficientPoint)
    (hq : Tendsto q atTop (nhds ((a, b), H))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖fiveNodeCoefficientMultiplierLogSum
            (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) (q n) -
          (-4 * (q n - ((a, b), H)).2 / H - 2 * betaAlpha / H *
            (fiveNodeCoefficientProductFirstVariationPolynomial
              a b (q n - ((a, b), H)).1.1
                (q n - ((a, b), H)).1.2
                (q n - ((a, b), H)).2).eval alpha)‖ ≤
        C * ‖q n - ((a, b), H)‖ ^ 2 := by
  obtain ⟨hregular, hzero⟩ :=
    fiveNodeCoefficientMultiplierLogSum_snoc_zero_of_signedProducts
      mu h H a b beta hH hcore hexternal
  obtain ⟨C, hC, hrem⟩ :=
    eventually_fiveNodeCoefficientMultiplierLogSum_quadratic_remainder
      (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) ((a, b), H)
        hregular q hq
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrem] with n hn
  let dp : FiveNodeMultiplierCoefficientPoint := q n - ((a, b), H)
  have hjet := deriv_fiveNodeCoefficientMultiplierLogSum_line_distinct
    mu alpha h H dp.2 a b dp.1.1 dp.1.2 beta betaAlpha
      hH hcore hexternal hinterp
  have hdp : ((dp.1.1, dp.1.2), dp.2) = dp := by
    calc
      ((dp.1.1, dp.1.2), dp.2) = (dp.1, dp.2) := by rw [Prod.eta dp.1]
      _ = dp := Prod.eta dp
  rw [hdp] at hjet
  rw [hzero, sub_zero, hjet] at hn
  simpa only [dp,
    fiveNodeCoefficientProductFirstVariationPolynomial_eval] using hn

/-- Multiplier expansion with the same coefficient norm and a single quadratic
constant, in the confluent Hermite branch. -/
theorem eventually_fiveNode_confluent_multiplierExpansion
    (mu : Fin 5 → ℝ) (c h H : ℝ)
    (a b : Fin 3 → ℝ) (beta : Fin 5 → ℝ) (kappa : ℝ)
    (hH : H ≠ 0)
    (hcore : ∀ i,
      monicCubicCoefficientEval a (mu i) *
          monicCubicCoefficientEval b (mu i) = H)
    (hexternal :
      monicCubicCoefficientEval a h * monicCubicCoefficientEval b h = -H)
    (hinterp : FiveNodeCompletionConfluentInterpolation
      mu c h beta kappa)
    (q : ℕ → FiveNodeMultiplierCoefficientPoint)
    (hq : Tendsto q atTop (nhds ((a, b), H))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ‖fiveNodeCoefficientMultiplierLogSum
            (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) (q n) -
          (-4 * (q n - ((a, b), H)).2 / H - 2 * kappa / H *
            (fiveNodeCoefficientProductFirstVariationPolynomial
              a b (q n - ((a, b), H)).1.1
                (q n - ((a, b), H)).1.2
                (q n - ((a, b), H)).2).derivative.eval c)‖ ≤
        C * ‖q n - ((a, b), H)‖ ^ 2 := by
  obtain ⟨hregular, hzero⟩ :=
    fiveNodeCoefficientMultiplierLogSum_snoc_zero_of_signedProducts
      mu h H a b beta hH hcore hexternal
  obtain ⟨C, hC, hrem⟩ :=
    eventually_fiveNodeCoefficientMultiplierLogSum_quadratic_remainder
      (Fin.snoc mu h) (Fin.snoc beta (1 : ℝ)) ((a, b), H)
        hregular q hq
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrem] with n hn
  let dp : FiveNodeMultiplierCoefficientPoint := q n - ((a, b), H)
  have hjet := deriv_fiveNodeCoefficientMultiplierLogSum_line_confluent
    mu c h H dp.2 a b dp.1.1 dp.1.2 beta kappa
      hH hcore hexternal hinterp
  have hdp : ((dp.1.1, dp.1.2), dp.2) = dp := by
    calc
      ((dp.1.1, dp.1.2), dp.2) = (dp.1, dp.2) := by rw [Prod.eta dp.1]
      _ = dp := Prod.eta dp
  rw [hdp] at hjet
  rw [hzero, sub_zero, hjet] at hn
  simpa only [dp] using hn

end

end ProofProject
