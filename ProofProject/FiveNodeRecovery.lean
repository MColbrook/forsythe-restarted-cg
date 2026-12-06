module

public import ProofProject.FiveNodeLagrange
public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Cubic recovery and pivot on five nodes

The five-node annihilator has one affine degree of freedom.  Its slope is the
cubic energy, and its intercept gives the fixed-fiber pivot.  A reciprocal
weighted-mean formula then makes the pivot canonical.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology

def fiveNodeNodalWeight (lam : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  Lagrange.nodalWeight Finset.univ lam i

def fiveNodePivot (lam w : Fin 5 → ℝ) : ℝ :=
  (∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 * lam i / w i) /
    ∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 / w i

/-- The apparent reciprocal singularities have been removed: this is the
normal used in the shortened endpoint-uniform proof. -/
def fiveNodeRegularNormal
    (lam : Fin 5 → ℝ) (w : Fin 5 → ℝ) (a : Fin 3 → ℝ) : ℝ :=
  generalMonicEnergy 3 lam w a *
    ∑ i : Fin 5, fiveNodeNodalWeight lam i /
      generalMonicEval 3 a (lam i)

/-- The reciprocal first moment about a pivot.  On a cubic five-node orbit it
equals `fiveNodeRegularNormal`, but this expression is convenient for the
exact return formulas. -/
def fiveNodeMomentNormal
    (lam w : Fin 5 → ℝ) (theta : ℝ) : ℝ :=
  ∑ i : Fin 5, w i / (lam i - theta)

/-- The positive reciprocal second moment about a pivot. -/
def fiveNodeMomentCurvature
    (lam w : Fin 5 → ℝ) (theta : ℝ) : ℝ :=
  ∑ i : Fin 5, w i / (lam i - theta) ^ 2

theorem lagrange_five_generalMonicEval_sum_zero
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (a : Fin 3 → ℝ) :
    ∑ i : Fin 5, fiveNodeNodalWeight lam i *
      generalMonicEval 3 a (lam i) = 0 := by
  let P := threeStepLimitPolynomial a
  have hdeg : P.degree < (5 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree
      (threeStepLimitPolynomial_isMonicOfDegree a).monic.ne_zero,
      (threeStepLimitPolynomial_isMonicOfDegree a).natDegree_eq]
    norm_num
  have h := lagrange_five_coeff_four hlam hdeg
  have hcoeff : P.coeff 4 = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [(threeStepLimitPolynomial_isMonicOfDegree a).natDegree_eq]
    omega
  rw [hcoeff] at h
  simpa [P, fiveNodeNodalWeight, threeStepLimitPolynomial_eval,
    threeStepLimitEval, mul_comm] using h

/-- The five-node parametrization, with the pivot initially obtained from the affine
annihilator. -/
theorem fiveNode_cubic_recovery_exists
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {a : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : generalMonicEnergy 3 lam w a ≠ 0) :
    ∃ theta : ℝ, ∀ i : Fin 5,
      w i * generalMonicEval 3 a (lam i) =
        generalMonicEnergy 3 lam w a * fiveNodeNodalWeight lam i *
          (lam i - theta) := by
  let v : Fin 5 → ℝ := fun i ↦ w i * generalMonicEval 3 a (lam i)
  have hvmom : ∀ j : Fin 3,
      ∑ i : Fin 5, v i * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [v] using horth j
  obtain ⟨b, hb⟩ := five_point_annihilator_affine hlam hvmom
  have hlower :
      ∑ i : Fin 5, v i * lowerPolynomialEval a (lam i) = 0 := by
    simpa [v] using generalMonic_orthogonal_lowerPolynomial horth a
  have hslope : (∑ i : Fin 5, v i * lam i ^ 3) =
      generalMonicEnergy 3 lam w a := by
    unfold generalMonicEnergy
    calc
      (∑ i : Fin 5, v i * lam i ^ 3) =
          (∑ i : Fin 5, v i * generalMonicEval 3 a (lam i)) -
            ∑ i : Fin 5, v i * lowerPolynomialEval a (lam i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold generalMonicEval
        ring
      _ = ∑ i : Fin 5, w i * generalMonicEval 3 a (lam i) ^ 2 := by
        rw [hlower, sub_zero]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [v]
        ring
  let theta := -b / generalMonicEnergy 3 lam w a
  refine ⟨theta, ?_⟩
  intro i
  change v i = generalMonicEnergy 3 lam w a *
    fiveNodeNodalWeight lam i * (lam i - theta)
  rw [hb i, hslope]
  change _ = generalMonicEnergy 3 lam w a *
    Lagrange.nodalWeight Finset.univ lam i * (lam i - theta)
  dsimp [theta]
  field_simp [hH]
  ring

theorem fiveNode_nodalWeight_ne_zero
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam) (i : Fin 5) :
    fiveNodeNodalWeight lam i ≠ 0 := by
  exact Lagrange.nodalWeight_ne_zero hlam.injOn (Finset.mem_univ i)

/-- The five-node parametrization: the recovery pivot equals the reciprocal-weight mean. -/
theorem fiveNode_cubic_recovery_pivot
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {a : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : 0 < generalMonicEnergy 3 lam w a) :
    ∀ i : Fin 5,
      w i * generalMonicEval 3 a (lam i) =
        generalMonicEnergy 3 lam w a * fiveNodeNodalWeight lam i *
          (lam i - fiveNodePivot lam w) := by
  obtain ⟨theta, hrecovery⟩ :=
    fiveNode_cubic_recovery_exists hlam horth hH.ne'
  let beta : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i ^ 2 / w i
  have hbeta (i : Fin 5) : 0 < beta i := by
    dsimp [beta]
    exact div_pos (sq_pos_of_ne_zero (fiveNode_nodalWeight_ne_zero hlam i)) (hw i)
  have hden : 0 < ∑ i : Fin 5, beta i := by
    exact (hbeta 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hbeta i).le) (Finset.mem_univ 0))
  have hpoint (i : Fin 5) :
      beta i * (lam i - theta) =
        fiveNodeNodalWeight lam i * generalMonicEval 3 a (lam i) /
          generalMonicEnergy 3 lam w a := by
    dsimp [beta]
    have hi := hrecovery i
    calc
      fiveNodeNodalWeight lam i ^ 2 / w i * (lam i - theta) =
          fiveNodeNodalWeight lam i /
              (w i * generalMonicEnergy 3 lam w a) *
            (generalMonicEnergy 3 lam w a *
              fiveNodeNodalWeight lam i * (lam i - theta)) := by
        field_simp [hH.ne', (hw i).ne']
      _ = fiveNodeNodalWeight lam i /
              (w i * generalMonicEnergy 3 lam w a) *
            (w i * generalMonicEval 3 a (lam i)) := by rw [← hi]
      _ = fiveNodeNodalWeight lam i * generalMonicEval 3 a (lam i) /
            generalMonicEnergy 3 lam w a := by
        field_simp [hH.ne', (hw i).ne']
  have hcenter : ∑ i : Fin 5, beta i * (lam i - theta) = 0 := by
    calc
      (∑ i : Fin 5, beta i * (lam i - theta)) =
          ∑ i : Fin 5,
            fiveNodeNodalWeight lam i * generalMonicEval 3 a (lam i) /
              generalMonicEnergy 3 lam w a := by
        apply Finset.sum_congr rfl
        intro i _
        exact hpoint i
      _ = (∑ i : Fin 5,
          fiveNodeNodalWeight lam i * generalMonicEval 3 a (lam i)) /
            generalMonicEnergy 3 lam w a := by rw [Finset.sum_div]
      _ = 0 := by rw [lagrange_five_generalMonicEval_sum_zero hlam]; simp
  have htheta : theta = fiveNodePivot lam w := by
    have hpivot : fiveNodePivot lam w =
        (∑ i : Fin 5, beta i * lam i) / ∑ i : Fin 5, beta i := by
      unfold fiveNodePivot
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        dsimp [beta]
        ring
    rw [hpivot]
    apply (eq_div_iff hden.ne').2
    change theta * (∑ i : Fin 5, beta i) =
      ∑ i : Fin 5, beta i * lam i
    have hexpand :
        (∑ i : Fin 5, beta i * (lam i - theta)) =
          (∑ i : Fin 5, beta i * lam i) -
            theta * ∑ i : Fin 5, beta i := by
      calc
        (∑ i : Fin 5, beta i * (lam i - theta)) =
            ∑ i : Fin 5, (beta i * lam i - beta i * theta) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (∑ i : Fin 5, beta i * lam i) -
              ∑ i : Fin 5, beta i * theta := by
          rw [Finset.sum_sub_distrib]
        _ = (∑ i : Fin 5, beta i * lam i) -
              theta * ∑ i : Fin 5, beta i := by
          rw [← Finset.sum_mul]
          ring
    rw [hexpand] at hcenter
    linarith
  simpa [htheta] using hrecovery

/-- Solved form of the five-node recovery identity. -/
theorem fiveNode_cubic_recovery_weight
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {a : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : 0 < generalMonicEnergy 3 lam w a)
    (heval : ∀ i, generalMonicEval 3 a (lam i) ≠ 0) :
    ∀ i : Fin 5, w i =
      generalMonicEnergy 3 lam w a * fiveNodeNodalWeight lam i *
        (lam i - fiveNodePivot lam w) /
          generalMonicEval 3 a (lam i) := by
  intro i
  apply (eq_div_iff (heval i)).2
  exact fiveNode_cubic_recovery_pivot hlam hw horth hH i

/-- The reciprocal-weight definition of the pivot, exposed in a form useful
for order arguments. -/
theorem fiveNodePivot_eq_weightedMean
    (lam w : Fin 5 → ℝ) :
    fiveNodePivot lam w =
      (∑ i : Fin 5,
          (fiveNodeNodalWeight lam i ^ 2 / w i) * lam i) /
        ∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 / w i := by
  unfold fiveNodePivot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The pivot lies in every closed interval containing the five nodes. -/
theorem fiveNodePivot_mem_Icc
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ lam i) (hhi : ∀ i, lam i ≤ hi) :
    fiveNodePivot lam w ∈ Set.Icc lo hi := by
  let beta : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i ^ 2 / w i
  have hbeta (i : Fin 5) : 0 < beta i := by
    dsimp [beta]
    exact div_pos (sq_pos_of_ne_zero (fiveNode_nodalWeight_ne_zero hlam i)) (hw i)
  have hden : 0 < ∑ i : Fin 5, beta i := by
    exact (hbeta 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hbeta i).le) (Finset.mem_univ 0))
  have hpivot : fiveNodePivot lam w =
      (∑ i : Fin 5, beta i * lam i) / ∑ i : Fin 5, beta i := by
    simpa [beta] using fiveNodePivot_eq_weightedMean lam w
  rw [hpivot]
  constructor
  · apply (le_div_iff₀ hden).2
    calc
      lo * ∑ i : Fin 5, beta i = ∑ i : Fin 5, beta i * lo := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i : Fin 5, beta i * lam i := by
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hlo i) (hbeta i).le
  · apply (div_le_iff₀ hden).2
    calc
      (∑ i : Fin 5, beta i * lam i) ≤ ∑ i : Fin 5, beta i * hi := by
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hhi i) (hbeta i).le
      _ = hi * ∑ i : Fin 5, beta i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- The apparently singular reciprocal normal is exactly its boundary-regular
recovery expression whenever no block factor vanishes. -/
theorem fiveNodeMomentNormal_eq_regularNormal
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) {a : Fin 3 → ℝ}
    (horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0)
    (hH : 0 < generalMonicEnergy 3 lam w a)
    (heval : ∀ i, generalMonicEval 3 a (lam i) ≠ 0) :
    fiveNodeMomentNormal lam w (fiveNodePivot lam w) =
      fiveNodeRegularNormal lam w a := by
  have hrec := fiveNode_cubic_recovery_pivot hlam hw horth hH
  unfold fiveNodeMomentNormal fiveNodeRegularNormal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hgap : lam i - fiveNodePivot lam w ≠ 0 := by
    intro hzero
    have hi := hrec i
    rw [hzero, mul_zero] at hi
    exact (mul_ne_zero (hw i).ne' (heval i)) hi
  calc
    w i / (lam i - fiveNodePivot lam w) =
        (w i * generalMonicEval 3 a (lam i)) /
          ((lam i - fiveNodePivot lam w) *
            generalMonicEval 3 a (lam i)) := by
      field_simp [hgap, heval i]
    _ = (generalMonicEnergy 3 lam w a * fiveNodeNodalWeight lam i *
          (lam i - fiveNodePivot lam w)) /
          ((lam i - fiveNodePivot lam w) *
            generalMonicEval 3 a (lam i)) := by rw [hrec i]
    _ = generalMonicEnergy 3 lam w a *
          (fiveNodeNodalWeight lam i / generalMonicEval 3 a (lam i)) := by
      field_simp [hgap, heval i]

end

end ProofProject
