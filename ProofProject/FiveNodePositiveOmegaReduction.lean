module

public import ProofProject.FiveNodePairedNeutralExclusion
public import ProofProject.FiveNodeCompletionPivotFiniteVariation

@[expose] public section


/-!
# Reduction of positive five-node omega rigidity to the one-sided neutral case

The paired cocycle rules out a neutral spectral node on each side of the
remaining completion root at any strictly positive completion omega point.
This module gives the resulting finite order reduction. Thus the only
orbit case still requiring the one-crossing estimate is the
case in which every neutral external node lies on one common side of the
remaining root.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cardinality-five completion polynomial has a unique monic linear
cofactor. This supplies the remaining root without adding a factorization
hypothesis to the eventual orbit theorem. -/
theorem threeStepCompletionPolynomial_factor_of_card_five
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    ∃ alpha : ℝ,
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha) := by
  let p := threeStepCompletionPolynomial data.cEven data.cOdd data.energy
  let d := Lagrange.nodal data.completion lam
  let r := p %ₘ d
  let q := p /ₘ d
  have hdMonic : d.Monic := by
    exact Lagrange.nodal_monic
  have hpRoot (i : ι) (hi : i ∈ data.completion) : p.eval (lam i) = 0 := by
    have hi' : i ∈ threeStepCompletionIndices lam data.cEven data.cOdd
        data.energy := by
      rw [← data.completion_eq]
      exact hi
    have heq := (Finset.mem_filter.mp hi').2
    simpa [p] using sub_eq_zero.mpr heq
  have hrRoot (i : ι) (hi : i ∈ data.completion) : r.eval (lam i) = 0 := by
    have hdecomp := Polynomial.modByMonic_add_div p d
    have hp := hpRoot i hi
    have hd : d.eval (lam i) = 0 := by
      exact Lagrange.eval_nodal_at_node hi
    have heval := congrArg (fun f : ℝ[X] ↦ f.eval (lam i)) hdecomp
    simp only [eval_add, eval_mul, hp, hd, zero_mul, add_zero] at heval
    exact heval
  have hrDegree : r.degree < (data.completion.card : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt p hdMonic
    simpa [d, Lagrange.degree_nodal] using h
  have hrZero : r = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      data.completion hlam.injOn hrDegree hrRoot
  have hpFactor : p = d * q := by
    have hdecomp := Polynomial.modByMonic_add_div p d
    change r + d * q = p at hdecomp
    rw [hrZero, zero_add] at hdecomp
    exact hdecomp.symm
  have hdDegree : d.IsMonicOfDegree 5 := by
    refine ⟨?_, hdMonic⟩
    simpa [d, Lagrange.natDegree_nodal] using hcard
  have hpDegree : p.IsMonicOfDegree 6 := by
    exact threeStepCompletionPolynomial_isMonicOfDegree _ _ _
  have hqDegree : q.IsMonicOfDegree 1 := by
    apply hdDegree.of_mul_left
    simpa [hpFactor] using hpDegree
  obtain ⟨c, hq⟩ := Polynomial.isMonicOfDegree_one_iff.mp hqDegree
  refine ⟨-c, ?_⟩
  rw [show threeStepCompletionPolynomial data.cEven data.cOdd data.energy = p
      by rfl, hpFactor, hq]
  congr 1
  simp

/-- The signed-neutral limiting multiplier condition.  Completion indices
have limiting product `+data.energy`; this predicate selects the other
unit-modulus alternative, with product `-data.energy`. -/
def FiveNodeCompletionNeutralIndex
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (i : ι) : Prop :=
  threeStepLimitEval data.cEven (lam i) *
      threeStepLimitEval data.cOdd (lam i) = -data.energy

/-- Relative to a proposed sixth completion root, all signed-neutral
spectral nodes lie strictly on one common side. -/
def FiveNodeCompletionNeutralIndicesOneSided
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (alpha : ℝ) : Prop :=
  (∀ i, FiveNodeCompletionNeutralIndex data i → lam i < alpha) ∨
    (∀ i, FiveNodeCompletionNeutralIndex data i → alpha < lam i)

/-- The precise remaining one-sided input: once the neutral set lies on one
side of the sixth root, a positive omega point fixes every omega pivot. -/
def FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) : Prop :=
  FiveNodeCompletionNeutralIndicesOneSided data alpha →
    FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard

/-- A positive omega point and the paired cocycle force the finite neutral
set to lie on one common side of the remaining completion root. -/
theorem fiveNodeCompletion_neutralIndicesOneSided_of_positiveOmega
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {w : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hwpos : ∀ i, 0 < w i) :
    FiveNodeCompletionNeutralIndicesOneSided data alpha := by
  classical
  by_cases hempty : ¬ ∃ i, FiveNodeCompletionNeutralIndex data i
  · left
    intro i hi
    exact False.elim (hempty ⟨i, hi⟩)
  · push_neg at hempty
    obtain ⟨i₀, hi₀⟩ := hempty
    have hneAlpha (i : ι) (hi : FiveNodeCompletionNeutralIndex data i) :
        lam i ≠ alpha := by
      intro heq
      have hf := congrArg
        (fun p : ℝ[X] ↦ p.eval (lam i)) hfactor
      simp only [threeStepCompletionPolynomial_eval, eval_mul, eval_sub,
        eval_X, eval_C, heq, sub_self, mul_zero] at hf
      dsimp [FiveNodeCompletionNeutralIndex] at hi
      rw [heq] at hi
      rw [hi] at hf
      linarith [data.energy_pos]
    rcases lt_or_gt_of_ne (hneAlpha i₀ hi₀) with hiLeft | hiRight
    · left
      intro j hj
      rcases lt_or_gt_of_ne (hneAlpha j hj) with hjLeft | hjRight
      · exact hjLeft
      · exact False.elim
          (false_of_positive_fiveNodeCompletion_omega_of_straddling_neutral_pair
            hlam hblock hnonzero data hcard hfactor hiLeft hjRight
            (by simpa [FiveNodeCompletionNeutralIndex] using hi₀)
            (by simpa [FiveNodeCompletionNeutralIndex] using hj)
            hw hwpos)
    · right
      intro j hj
      rcases lt_or_gt_of_ne (hneAlpha j hj) with hjLeft | hjRight
      · exact False.elim
          (false_of_positive_fiveNodeCompletion_omega_of_straddling_neutral_pair
            hlam hblock hnonzero data hcard hfactor hjLeft hiRight
            (by simpa [FiveNodeCompletionNeutralIndex] using hj)
            (by simpa [FiveNodeCompletionNeutralIndex] using hi₀)
            hw hwpos)
      · exact hjRight

/-- The full positive-omega rigidity predicate now follows from only the
one-sided neutral case.  The distinct/confluent paired split is completely
discharged by the unified paired interpolation theorem. -/
theorem fiveNodeCompletion_positiveOmegaPivotRigidity_of_oneSidedNeutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (honeSided :
      FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
        hlam data hcard alpha) :
    FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard := by
  intro w hw hwpos
  exact honeSided
    (fiveNodeCompletion_neutralIndicesOneSided_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw hwpos)
    hw hwpos

end

end ProofProject
