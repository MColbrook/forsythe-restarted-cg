module

public import ProofProject.FiveNodeOuterPivotExclusion

@[expose] public section


/-!
# Canonical-pivot form of the five-node interlacing bridge

The reciprocal-weight pivot is a strict positive weighted mean of the five
distinct nodes.  Positivity of a recovery identity also prevents its
parameter from equalling any retained node.  These facts discharge the last
two boundary hypotheses of the elementary Gaussian interlacing theorem.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Set Polynomial

set_option maxHeartbeats 1000000

/-- The canonical reciprocal-weight pivot lies strictly between the extreme
nodes when all five weights are positive. -/
theorem fiveNodePivot_mem_Ioo_extremeNodes
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i) :
    fiveNodePivot lam w ∈ Ioo (lam 0) (lam 4) := by
  let beta : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i ^ 2 / w i
  have hbeta (i : Fin 5) : 0 < beta i := by
    dsimp [beta]
    exact div_pos (sq_pos_of_ne_zero (fiveNode_nodalWeight_ne_zero hlam i))
      (hw i)
  have hden : 0 < ∑ i : Fin 5, beta i :=
    (hbeta 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hbeta i).le) (Finset.mem_univ 0))
  have hpivot : fiveNodePivot lam w =
      (∑ i : Fin 5, beta i * lam i) / ∑ i : Fin 5, beta i := by
    simpa [beta] using fiveNodePivot_eq_weightedMean lam w
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hlo (i : Fin 5) : lam 0 ≤ lam i := by
    fin_cases i
    · exact le_rfl
    · exact h01.le
    · exact (lt_trans h01 h12).le
    · exact (lt_trans (lt_trans h01 h12) h23).le
    · exact (lt_trans (lt_trans (lt_trans h01 h12) h23) h34).le
  have hhi (i : Fin 5) : lam i ≤ lam 4 := by
    fin_cases i
    · exact (lt_trans (lt_trans (lt_trans h01 h12) h23) h34).le
    · exact (lt_trans (lt_trans h12 h23) h34).le
    · exact (lt_trans h23 h34).le
    · exact h34.le
    · exact le_rfl
  have hlowerTerm (i : Fin 5) :
      0 ≤ beta i * (lam i - lam 0) :=
    mul_nonneg (hbeta i).le (sub_nonneg.mpr (hlo i))
  have hlowerOne : 0 < beta 1 * (lam 1 - lam 0) :=
    mul_pos (hbeta 1) (sub_pos.mpr h01)
  have hlowerSum : 0 < ∑ i : Fin 5, beta i * (lam i - lam 0) :=
    hlowerOne.trans_le
      (Finset.single_le_sum (fun i _ ↦ hlowerTerm i) (Finset.mem_univ 1))
  have hlowerDiff :
      (∑ i : Fin 5, beta i * lam i) -
          lam 0 * (∑ i : Fin 5, beta i) =
        ∑ i : Fin 5, beta i * (lam i - lam 0) := by
    calc
      (∑ i : Fin 5, beta i * lam i) -
            lam 0 * (∑ i : Fin 5, beta i) =
          ∑ i : Fin 5, (beta i * lam i - beta i * lam 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      _ = ∑ i : Fin 5, beta i * (lam i - lam 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hupperTerm (i : Fin 5) :
      0 ≤ beta i * (lam 4 - lam i) :=
    mul_nonneg (hbeta i).le (sub_nonneg.mpr (hhi i))
  have hupperZero : 0 < beta 0 * (lam 4 - lam 0) :=
    mul_pos (hbeta 0)
      (sub_pos.mpr (lt_trans (lt_trans (lt_trans h01 h12) h23) h34))
  have hupperSum : 0 < ∑ i : Fin 5, beta i * (lam 4 - lam i) :=
    hupperZero.trans_le
      (Finset.single_le_sum (fun i _ ↦ hupperTerm i) (Finset.mem_univ 0))
  have hupperDiff :
      lam 4 * (∑ i : Fin 5, beta i) -
          (∑ i : Fin 5, beta i * lam i) =
        ∑ i : Fin 5, beta i * (lam 4 - lam i) := by
    calc
      lam 4 * (∑ i : Fin 5, beta i) -
            (∑ i : Fin 5, beta i * lam i) =
          ∑ i : Fin 5, (beta i * lam 4 - beta i * lam i) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      _ = ∑ i : Fin 5, beta i * (lam 4 - lam i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  rw [hpivot]
  constructor
  · apply (lt_div_iff₀ hden).2
    linarith [hlowerDiff, hlowerSum]
  · apply (div_lt_iff₀ hden).2
    linarith [hupperDiff, hupperSum]

/-- A positive recovery parameter cannot coincide with a retained node. -/
theorem fiveNode_positive_recovery_parameter_ne_nodes
    {lam w : Fin 5 → ℝ} (hw : ∀ i, 0 < w i)
    {theta : ℝ} {Q : ℝ[X]}
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i)) :
    ∀ i : Fin 5, theta ≠ lam i := by
  intro i heq
  have hi := hw i
  rw [hrec i, heq, sub_self, mul_zero, zero_mul] at hi
  exact lt_irrefl 0 hi

/-- The complete common strict-interlacing theorem at a canonical positive
five-node fixed pair.  No interlacing, pivot-location, or node-avoidance
hypothesis remains. -/
theorem positiveFixedPair_commonSecondKindInterlacing_at_canonicalPivot
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam wP) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam wP) * P.eval (lam i)) :
    FiveNodeCommonSecondKindInterlacing
      lam (fiveNodePivot lam wP) alpha P Q := by
  exact positiveFixedPair_commonSecondKindInterlacing_of_pivot_interior
    hlam hord hP hQ hH hwP hwQ
    (fiveNodePivot_mem_Ioo_extremeNodes hlam hord hwP)
    (fiveNode_positive_recovery_parameter_ne_nodes hwP hrecP)
    hfactor hrecP hrecQ

/-- Orbit version: the partner recovery formula is forced by the
first canonical recovery, the completed product, and the usual squared
cubic weight update. -/
theorem positiveFixedPair_commonSecondKindInterlacing_of_canonicalRecovery_update
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam wP) * Q.eval (lam i))
    (hupdate : ∀ i : Fin 5,
      wQ i = wP i * P.eval (lam i) ^ 2 / H) :
    FiveNodeCommonSecondKindInterlacing
      lam (fiveNodePivot lam wP) alpha P Q := by
  have hprod := fiveNode_product_at_nodes_of_completedFactor hfactor
  have hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam wP) * P.eval (lam i) := by
    intro i
    rw [hupdate i, hrecP i]
    have hp := hprod i
    field_simp [hH.ne']
    rw [← hp]
    ring
  exact positiveFixedPair_commonSecondKindInterlacing_at_canonicalPivot
    hlam hord hP hQ hH hwP hwQ hfactor hrecP hrecQ

/-- Direct exact-block corollary.  Recognition supplies the canonical
orthogonal cubic, positive energy, recovery formula, and squared weight
update; the only completion-side inputs are the monic partner cubic and its
degree-six completed-factor identity. -/
theorem positiveFiveNodeBlock_commonSecondKindInterlacing
    {lam y z : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0)
    {alpha : ℝ} {Q : ℝ[X]}
    (hQ : Q.IsMonicOfDegree 3)
    (hfactor :
      threeStepLimitPolynomial (threeStepCoefficients lam y) * Q -
          C (threeStepEnergy lam y) =
        Lagrange.nodal Finset.univ lam * (X - C alpha)) :
    FiveNodeCommonSecondKindInterlacing lam
      (fiveNodePivot lam (spectralWeight y)) alpha
      (threeStepLimitPolynomial (threeStepCoefficients lam y)) Q := by
  let P := threeStepLimitPolynomial (threeStepCoefficients lam y)
  let H := threeStepEnergy lam y
  let wP := spectralWeight y
  let wQ := spectralWeight z
  have hwP : ∀ i, 0 < wP i := by
    intro i
    exact sq_pos_of_ne_zero (hy i)
  have hwQ : ∀ i, 0 < wQ i := by
    intro i
    exact sq_pos_of_ne_zero (hz i)
  have hP : P.IsMonicOfDegree 3 := by
    exact threeStepLimitPolynomial_isMonicOfDegree _
  have hH : 0 < H := by
    exact isThreeStepSpectralBlock_energy_pos hyz
  have hfactor' : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    exact hfactor
  have hprod : ∀ i : Fin 5, P.eval (lam i) * Q.eval (lam i) = H :=
    fiveNode_product_at_nodes_of_completedFactor hfactor'
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, wP i *
        generalMonicEval 3 (threeStepCoefficients lam y) (lam i) *
          lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [wP, threeStepEval] using
      isThreeStepSpectralBlock_orthogonal hyz j
  have hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam wP) * Q.eval (lam i) := by
    apply fiveNode_canonical_fixedPair_recovery hlam hwP horth
    · simpa [H, threeStepEnergy, cubicMonicEnergy,
        generalMonicEnergy] using hH
    · intro i
      simpa [P, H, wP, threeStepLimitPolynomial_eval, threeStepLimitEval,
        threeStepEval, threeStepEnergy, cubicMonicEnergy,
        generalMonicEnergy] using hprod i
  have hupdate : ∀ i : Fin 5,
      wQ i = wP i * P.eval (lam i) ^ 2 / H := by
    intro i
    simpa [wP, wQ, P, H, threeStepLimitPolynomial_eval,
      threeStepLimitEval, threeStepEval] using
      isThreeStepSpectralBlock_weight_update hyz i
  exact positiveFixedPair_commonSecondKindInterlacing_of_canonicalRecovery_update
    hlam hord hP hQ hH hwP hwQ hfactor' hrecP hupdate

end

end ProofProject
