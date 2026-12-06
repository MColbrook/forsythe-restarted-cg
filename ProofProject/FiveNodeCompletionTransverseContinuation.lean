module

public import ProofProject.FiveNodeCompletionActualTransverseSeparation

@[expose] public section


/-!
# Collision-safe continuation of the five-node transverse coordinate

The virtual-six-node definition becomes singular when the labelled
missing root coincides with a retained node. The exact top-coefficient
formula for its value at the missing root has no such singularity. This
module takes that formula as the ordinary-power continuation, proves that it
agrees with the virtual chart off collisions, and transports it along the
actual completion return without a root-distinctness assumption.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordinary-power continuation of `U(alpha)`.  It is the exact value of the
virtual affine factor normal away from collisions, but its formula only uses
the five retained nodes and therefore remains defined at a collision. -/
def fiveNodeContinuedFactorNormalAtMissingRoot
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  R.coeff 4 +
    (-fiveNodeCurrentRecoveryPivot mu w -
        (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5) *
      R.coeff 5

/-- Collision-safe continuation of `e = -U(alpha)/(alpha-theta)`. -/
def fiveNodeContinuedTransverseE
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  -fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w /
    (alpha - fiveNodeCurrentRecoveryPivot mu w)

/-- Collision-safe continuation of the adapted coordinate
`q = sign(alpha-theta) e`. -/
def fiveNodeContinuedTransverseQ
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ :=
  Real.sign (alpha - fiveNodeCurrentRecoveryPivot mu w) *
    fiveNodeContinuedTransverseE mu alpha w

/-- Off collisions the ordinary-power continuation is the
existing virtual factor-normal evaluation. -/
theorem fiveNodeContinuedFactorNormalAtMissingRoot_eq_virtual
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w =
      (fiveNodeVirtualFactorNormal mu alpha w).eval alpha := by
  symm
  simpa [fiveNodeContinuedFactorNormalAtMissingRoot] using
    (fiveNodeVirtualFactorNormal_eval_missingRoot_eq_defectTop
      hmu halpha hw)

/-- Off collisions the continued adapted coordinate agrees with the source
virtual coordinate exactly, not merely to leading order. -/
theorem fiveNodeContinuedTransverseQ_eq_virtual
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    fiveNodeContinuedTransverseQ mu alpha w =
      fiveNodeVirtualTransverseQ mu alpha w := by
  unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
    fiveNodeVirtualTransverseQ fiveNodeVirtualTransverseE
    fiveNodeVirtualTransverseGap
  rw [fiveNodeContinuedFactorNormalAtMissingRoot_eq_virtual
    hmu halpha hw]

/-- The continued missing-root normal is invariant under a common nonzero
weight scale on the regular locus. -/
theorem fiveNodeContinuedFactorNormalAtMissingRoot_const_mul
    {mu w : Fin 5 → ℝ} {alpha c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (hdetScaled :
      (finiteMomentGram 3 mu (fun i ↦ c * w i)).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0) :
    fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
        (fun i ↦ c * w i) =
      fiveNodeContinuedFactorNormalAtMissingRoot mu alpha w := by
  have hP := threeStepWeightPolynomial_const_mul
    (lam := mu) (w := w) (c := c) hc hdet hdetScaled
  have hmap := threeStepWeightMap_const_mul
    (lam := mu) (w := w) (c := c) hc hdet hdetScaled henergy
  have hpivot := fiveNodeCurrentRecoveryPivot_const_mul
    hc hdet hdetScaled
  unfold fiveNodeContinuedFactorNormalAtMissingRoot
    fiveNodeVirtualCubicProductDefect
  rw [hP, hmap, hpivot]

/-- The whole collision-safe adapted coordinate is scale invariant. -/
theorem fiveNodeContinuedTransverseQ_const_mul
    {mu w : Fin 5 → ℝ} {alpha c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (hdetScaled :
      (finiteMomentGram 3 mu (fun i ↦ c * w i)).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0) :
    fiveNodeContinuedTransverseQ mu alpha (fun i ↦ c * w i) =
      fiveNodeContinuedTransverseQ mu alpha w := by
  unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
  rw [fiveNodeCurrentRecoveryPivot_const_mul hc hdet hdetScaled,
    fiveNodeContinuedFactorNormalAtMissingRoot_const_mul
      hc hdet hdetScaled henergy]

/-- The continued coordinate on the actual ordered completion tail. -/
def fiveNodeCompletionActualContinuedTransverseQ
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) (n : ℕ) : ℝ :=
  fiveNodeContinuedTransverseQ
    (orderedCompletionSpectrum hlam data hcard) alpha
    (orderedCompletionRetraction hlam data hcard n)

/-- The finite-external return transports the continued coordinate
to the next actual-tail value, including at root collisions. -/
theorem fiveNodeCompletion_continuedTransverseQ_externalReturn_eq_next
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (alpha : ℝ) (n : ℕ) :
    fiveNodeContinuedTransverseQ
        (orderedCompletionSpectrum hlam data hcard) alpha
        (fiveNodeExternalReturnedCoreRescaled
          (orderedCompletionSpectrum hlam data hcard) lam
          (orderedCompletionRetraction hlam data hcard n) data.energy
          (fiveNodeCompletionActualExternalMass data n)) =
      fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha (n + 1) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let wNext := orderedCompletionRetraction hlam data hcard (n + 1)
  obtain ⟨c, hc, hreturned⟩ :=
    fiveNodeCompletion_externalReturnedCoreRescaled_eq_pos_mul_next
      hlam hblock hnonzero data hcard n
  rw [show fiveNodeCompletionActualExternalMass data n =
      fiveNodeCompletionExternalMass data
        (spectralWeight (y (2 * n))) by rfl,
    hreturned]
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwNext : ∀ i, 0 < wNext i := by
    intro i
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard (n + 1) i
  have hdet : (finiteMomentGram 3 mu wNext).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwNext
  have hdetScaled :
      (finiteMomentGram 3 mu (fun i ↦ c * wNext i)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu
      (fun i ↦ mul_pos hc (hwNext i))
  have henergy : threeStepWeightEnergy mu wNext ≠ 0 :=
    (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hwNext).ne'
  simpa [fiveNodeCompletionActualContinuedTransverseQ, mu, wNext] using
    fiveNodeContinuedTransverseQ_const_mul
      (alpha := alpha) hc.ne' hdet hdetScaled henergy

/-- The continued missing-root normal tends to zero on the actual tail,
with no root-distinctness hypothesis. -/
theorem fiveNodeCompletion_continuedFactorNormalAtMissingRoot_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    Tendsto
      (fun n ↦ fiveNodeContinuedFactorNormalAtMissingRoot
        (orderedCompletionSpectrum hlam data hcard) alpha
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let theta : ℕ → ℝ := fun n ↦ fiveNodeCurrentRecoveryPivot mu (w n)
  let R : ℕ → ℝ[X] := fun n ↦
    fiveNodeCompletionActualProductDefect hlam data hcard alpha n
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let M : ℝ := ∑ i : Fin 5, |mu i|
  let B : ℝ := M + |D.coeff 5|
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k j ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
        hcard n i
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnode (i : Fin 5) : |mu i| ≤ M := by
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (mu j))
      (Finset.mem_univ i)
  have hthetaAbs (n : ℕ) : |theta n| ≤ M := by
    have hpivot : fiveNodePivot mu (w n) ∈ Icc (-M) M := by
      apply fiveNodePivot_mem_Icc hmu (hw n)
      · intro i
        exact (abs_le.mp (hnode i)).1
      · intro i
        exact (le_abs_self (mu i)).trans (hnode i)
    dsimp only [theta]
    rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu (hw n)]
    exact abs_le.mpr hpivot
  have hcoeffBound (n : ℕ) :
      |-theta n - D.coeff 5| ≤ B := by
    calc
      |-theta n - D.coeff 5| ≤ |-theta n| + |-D.coeff 5| :=
        abs_add_le _ _
      _ = |theta n| + |D.coeff 5| := by rw [abs_neg, abs_neg]
      _ ≤ M + |D.coeff 5| := add_le_add (hthetaAbs n) le_rfl
      _ = B := rfl
  have htop := fiveNodeCompletionActualProductDefect_top_tendsto_zero
    hlam hblock data hcard hfactor
  have hR5abs : Tendsto (fun n ↦ |(R n).coeff 5|) atTop (nhds 0) := by
    simpa [R] using htop.1.abs
  have hscaled : Tendsto (fun n ↦ B * |(R n).coeff 5|)
      atTop (nhds 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ B)
      atTop (nhds B)).mul hR5abs
    convert ht using 1 <;> simp
  have hprodAbs : Tendsto
      (fun n ↦ |(-theta n - D.coeff 5) * (R n).coeff 5|)
      atTop (nhds 0) := by
    apply squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun n ↦ ?_) hscaled
    rw [abs_mul]
    exact mul_le_mul (hcoeffBound n) le_rfl (abs_nonneg _) (by
      exact add_nonneg hM (abs_nonneg _))
  have hprod : Tendsto
      (fun n ↦ (-theta n - D.coeff 5) * (R n).coeff 5)
      atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs] using hprodAbs
  have hsum : Tendsto
      (fun n ↦ (R n).coeff 4 +
        (-theta n - D.coeff 5) * (R n).coeff 5)
      atTop (nhds 0) := by
    have ht := htop.2.add hprod
    convert ht using 1 <;> simp [R]
  simpa [fiveNodeContinuedFactorNormalAtMissingRoot, mu, w, theta, R, D,
    fiveNodeCompletionActualProductDefect] using hsum

/-- Uniform separation from the pivot turns the preceding collision-safe
normal convergence into collision-safe `q_n → 0`. -/
theorem fiveNodeCompletionActualContinuedTransverseQ_tendsto_zero_of_uniform_gap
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
    {g0 : ℝ} (hg0 : 0 < g0)
    (hgap : ∀ᶠ n in atTop,
      g0 ≤ |alpha - fiveNodeCurrentRecoveryPivot
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n)|) :
    Tendsto (fiveNodeCompletionActualContinuedTransverseQ
      hlam data hcard alpha) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦
    fiveNodeContinuedFactorNormalAtMissingRoot
      (orderedCompletionSpectrum hlam data hcard) alpha
      (orderedCompletionRetraction hlam data hcard n)
  let g : ℕ → ℝ := fun n ↦
    alpha - fiveNodeCurrentRecoveryPivot
      (orderedCompletionSpectrum hlam data hcard)
      (orderedCompletionRetraction hlam data hcard n)
  have hu : Tendsto u atTop (nhds 0) := by
    simpa [u] using
      fiveNodeCompletion_continuedFactorNormalAtMissingRoot_tendsto_zero
        hlam hblock hnonzero data hcard hfactor
  have hq := tendsto_signed_neg_div_zero_of_uniform_gap hu hg0
    (by simpa [g] using hgap)
  change Tendsto (fun n ↦ Real.sign (g n) * (-u n / g n))
    atTop (nhds 0)
  exact hq

/-- Cluster confinement supplies the required gap automatically, so the
continued coordinate tends to zero on either selected pivot side even when
the labelled missing root collides with a retained completion node. -/
theorem fiveNodeCompletionActualContinuedTransverseQ_tendsto_zero_of_clusterIcc
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {ell r alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hpivotIcc : ∀ {v : Fin 5 → ℝ},
      MapClusterPt v atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard v ∈ Icc ell r)
    (hside : r < alpha ∨ alpha < ell) :
    Tendsto (fiveNodeCompletionActualContinuedTransverseQ
      hlam data hcard alpha) atTop (nhds 0) := by
  obtain ⟨g0, hg0, hgap⟩ :=
    fiveNodeCompletion_eventually_uniform_transverseGap_of_clusterIcc
      hlam hblock hnonzero data hcard hpivotIcc hside
  exact
    fiveNodeCompletionActualContinuedTransverseQ_tendsto_zero_of_uniform_gap
      hlam hblock hnonzero data hcard hfactor hg0 hgap

end

end ProofProject
