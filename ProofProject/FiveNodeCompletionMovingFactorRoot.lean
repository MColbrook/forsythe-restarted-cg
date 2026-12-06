module

public import ProofProject.FiveNodeMovingFactorRootSequence
public import ProofProject.FiveNodeActualFaceDrift
public import ProofProject.ThreeStepCompletionRetractionPositive
public import ProofProject.SixNodeSmoothRecoveredCoordinates

@[expose] public section


/-!
# The moving five-node factor root on a completion tail

The reciprocal formula for the five-node pivot is unsuitable at a boundary
weight. The cubic recovery identity gives an equal, endpoint-safe formula:
it is affine in one weight once the canonical cubic and its energy are used.
This module uses that formula to construct the actual moving pivot of the
ordered completion pseudo-orbit, proves that it tracks the specified affine
omega-coordinate, and proves square summability of its shear.

Adjoining the missing completion root with zero weight turns the same
recovery identity into a six-node recovered quadratic
`(X - theta) (X - alpha)`. Thus the sequence below is not an abstract smooth
root selection: at every finite time it is a labelled root of an exact
factor-recovery phase, including when the limiting pivot is an endpoint.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Endpoint-safe current recovery pivot.  Unlike `fiveNodePivot`, this
formula has no reciprocal weight. -/
def fiveNodeCurrentRecoveryPivot
    (lam w : Fin 5 → ℝ) : ℝ :=
  lam 0 -
    w 0 * threeStepWeightEval lam w (lam 0) /
      (threeStepWeightEnergy lam w * fiveNodeNodalWeight lam 0)

/-- On a positive regular five-node weight, the endpoint-safe recovery
formula is exactly the canonical reciprocal pivot. -/
theorem fiveNodeCurrentRecoveryPivot_eq_pivot
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) :
    fiveNodeCurrentRecoveryPivot lam w = fiveNodePivot lam w := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, w i *
          generalMonicEval 3 (generalMonicCoefficients 3 lam w) (lam i) *
            lam i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 lam w hdet
  have hH : 0 < generalMonicEnergy 3 lam w
      (generalMonicCoefficients 3 lam w) := by
    simpa [threeStepWeightEnergy, cubicMonicEnergy, generalMonicEnergy] using
      fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hrec := fiveNode_cubic_recovery_pivot hlam hw horth hH (0 : Fin 5)
  unfold fiveNodeCurrentRecoveryPivot
  rw [show threeStepWeightEval lam w (lam 0) =
      generalMonicEval 3 (generalMonicCoefficients 3 lam w) (lam 0) by rfl]
  rw [show threeStepWeightEnergy lam w =
      generalMonicEnergy 3 lam w
        (generalMonicCoefficients 3 lam w) by rfl]
  rw [hrec]
  field_simp [hH.ne', fiveNode_nodalWeight_ne_zero hlam 0]
  ring

/-- The endpoint-safe current recovery pivot is smooth at every
determinant- and energy-regular weight, with no positivity hypothesis on
individual coordinates. -/
theorem contDiffAt_fiveNodeCurrentRecoveryPivot
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    ContDiffAt ℝ ⊤ (fiveNodeCurrentRecoveryPivot lam) w := by
  have hw0 : ContDiffAt ℝ ⊤ (fun v : Fin 5 → ℝ ↦ v 0) w :=
    contDiffAt_apply ℝ (fun _ ↦ ℝ) 0 w
  have heval : ContDiffAt ℝ ⊤
      (fun v : Fin 5 → ℝ ↦ threeStepWeightEval lam v (lam 0)) w :=
    contDiffAt_threeStepWeightEval lam hdet (lam 0)
  have hE : ContDiffAt ℝ ⊤ (threeStepWeightEnergy lam) w :=
    contDiffAt_threeStepWeightEnergy lam hdet
  have hc : fiveNodeNodalWeight lam 0 ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam 0
  unfold fiveNodeCurrentRecoveryPivot
  exact contDiffAt_const.sub ((hw0.mul heval).div
    (hE.mul contDiffAt_const) (mul_ne_zero henergy hc))

/-! ## The virtual missing node and the exact recovered quadratic -/

/-- Adjoin the missing completion root as the last labelled virtual node. -/
def fiveNodeVirtualSpectrum (lam : Fin 5 → ℝ) (alpha : ℝ) : Fin 6 → ℝ :=
  Fin.snoc lam alpha

/-- Adjoin zero weight at the virtual node. -/
def fiveNodeVirtualWeight (w : Fin 5 → ℝ) : Fin 6 → ℝ :=
  Fin.snoc w 0

@[simp]
theorem fiveNodeVirtualSpectrum_castSucc
    (lam : Fin 5 → ℝ) (alpha : ℝ) (i : Fin 5) :
    fiveNodeVirtualSpectrum lam alpha i.castSucc = lam i := by
  simp [fiveNodeVirtualSpectrum]

@[simp]
theorem fiveNodeVirtualSpectrum_last
    (lam : Fin 5 → ℝ) (alpha : ℝ) :
    fiveNodeVirtualSpectrum lam alpha (Fin.last 5) = alpha := by
  exact @Fin.snoc_last 5 (fun _ ↦ ℝ) alpha lam

@[simp]
theorem fiveNodeVirtualWeight_castSucc (w : Fin 5 → ℝ) (i : Fin 5) :
    fiveNodeVirtualWeight w i.castSucc = w i := by
  simp [fiveNodeVirtualWeight]

@[simp]
theorem fiveNodeVirtualWeight_last (w : Fin 5 → ℝ) :
    fiveNodeVirtualWeight w (Fin.last 5) = 0 := by
  exact @Fin.snoc_last 5 (fun _ ↦ ℝ) 0 w

/-- The virtual six-node nodal polynomial is the five-node nodal polynomial
times the missing linear factor. -/
theorem sixNodeNodalPolynomial_fiveNodeVirtualSpectrum
    (lam : Fin 5 → ℝ) (alpha : ℝ) :
    sixNodeNodalPolynomial (fiveNodeVirtualSpectrum lam alpha) =
      Lagrange.nodal Finset.univ lam * (X - C alpha) := by
  rw [sixNodeNodalPolynomial, Lagrange.nodal, Fin.prod_univ_castSucc]
  simp only [fiveNodeVirtualSpectrum_castSucc,
    fiveNodeVirtualSpectrum_last]
  rfl

/-- Exact change of the nodal recovery unit after adjoining the missing
node. -/
theorem sixNodeNodalWeight_fiveNodeVirtualSpectrum_castSucc
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ lam i) (i : Fin 5) :
    sixNodeNodalWeight (fiveNodeVirtualSpectrum lam alpha) i.castSucc =
      fiveNodeNodalWeight lam i / (lam i - alpha) := by
  rw [sixNodeNodalWeight, fiveNodeNodalWeight,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ _),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ _)]
  have hpoly :
      Lagrange.nodal Finset.univ (fiveNodeVirtualSpectrum lam alpha) =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    simpa [sixNodeNodalPolynomial] using
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum lam alpha
  rw [hpoly]
  simp only [Polynomial.derivative_mul, eval_add, eval_mul, derivative_X,
    derivative_C, sub_zero, eval_one, eval_sub, eval_X, eval_C]
  rw [fiveNodeVirtualSpectrum_castSucc]
  simp only [Lagrange.eval_nodal_at_node (Finset.mem_univ i),
    zero_mul, add_zero]
  have hD : (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) ≠ 0 := by
    simpa [fiveNodeNodalWeight,
      Lagrange.nodalWeight_eq_eval_derivative_nodal
      (s := (Finset.univ : Finset (Fin 5))) (v := lam)
      (i := i) (Finset.mem_univ i)] using
        fiveNode_nodalWeight_ne_zero hlam i
  have hgap : lam i - alpha ≠ 0 := sub_ne_zero.mpr (Ne.symm (halpha i))
  field_simp [hD, hgap]

/-! ## The actual moving pivot on the completion pseudo-orbit -/

/-- The finite-time five-node pivot, written with the endpoint-safe
recovery formula. Every finite ordered completion retraction is positive,
so this is also the ordinary reciprocal pivot. -/
def fiveNodeCompletionMovingPivot
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) : ℝ :=
  fiveNodeCurrentRecoveryPivot
    (orderedCompletionSpectrum hlam data hcard)
    (orderedCompletionRetraction hlam data hcard n)

/-- At every finite time the endpoint-safe moving pivot is the canonical
five-node pivot. -/
theorem fiveNodeCompletionMovingPivot_eq_pivot
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) :
    fiveNodeCompletionMovingPivot hlam data hcard n =
      fiveNodePivot
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n) := by
  apply fiveNodeCurrentRecoveryPivot_eq_pivot
  · exact
      (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  · intro i
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i

/-- The current recovery-pivot map has one Lipschitz constant on every
determinant- and energy-safe compact. -/
theorem exists_real_lipschitz_bound_fiveNodeCurrentRecoveryPivot_regularCompact
    (lam : Fin 5 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        ∀ v ∈ threeStepWeightRegularCompact lam delta energy,
          dist (fiveNodeCurrentRecoveryPivot lam w)
              (fiveNodeCurrentRecoveryPivot lam v) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightRegularCompact lam hdelta)
  intro w hw
  exact (contDiffAt_fiveNodeCurrentRecoveryPivot hlam
    (threeStepWeightRegularCompact_det_ne hdelta hw)
    (threeStepWeightRegularCompact_energy_ne henergy hw)).of_le (by norm_num)

/-- The moving pivot tracks the specified affine recovery coordinate.
This remains when an omega point is a pivot endpoint: neither side
divides by a retained weight. -/
theorem ThreeStepCompletionData.fiveNodeCompletionMovingPivot_tracks
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Tendsto
      (fun n ↦ fiveNodeCompletionMovingPivot hlam data hcard n -
        fiveNodeCompletionRecoveryPivot hlam data hcard
          (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let a : ℕ → Fin 3 → ℝ := fun n ↦
    generalMonicCoefficients 3 mu (w n)
  let Hn : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (w n)
  let c := fiveNodeNodalWeight mu 0
  let ratio : ℕ → ℝ := fun n ↦
    generalMonicEval 3 (a n) (mu 0) / (Hn n * c)
  let ratioStar : ℝ :=
    threeStepLimitEval data.cEven (mu 0) / (data.energy * c)
  have hc : c ≠ 0 := by
    exact fiveNode_nodalWeight_ne_zero
      (orderedCompletionSpectrum_strictMono hlam data hcard).injective 0
  have ha : Tendsto a atTop (nhds data.cEven) := by
    simpa only [a, mu, w] using
      data.ordered_retraction_coefficients_tendsto_even hlam hblock hcard
  have heval : Tendsto
      (fun n ↦ generalMonicEval 3 (a n) (mu 0)) atTop
      (nhds (threeStepLimitEval data.cEven (mu 0))) := by
    simpa [threeStepLimitEval] using
      tendsto_threeStepLimitEval_of_coefficients ha (mu 0)
  have hH : Tendsto Hn atTop (nhds data.energy) := by
    simpa only [Hn, mu, w] using
      data.ordered_retraction_weightEnergy_tendsto hlam hblock hcard
  have hratio : Tendsto ratio atTop (nhds ratioStar) := by
    dsimp only [ratio, ratioStar]
    exact heval.div (hH.mul tendsto_const_nhds)
      (mul_ne_zero data.energy_pos.ne' hc)
  have hratioDiff : Tendsto (fun n ↦ ratio n - ratioStar)
      atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ ratioStar) atTop
        (nhds ratioStar) := tendsto_const_nhds
    simpa using hratio.sub hconst
  have habsRatio : Tendsto (fun n ↦ |ratio n - ratioStar|)
      atTop (nhds 0) := by
    simpa using hratioDiff.abs
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 5) := by
    simpa only [w] using
      orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) n
  have hbound (n : ℕ) :
      |fiveNodeCompletionMovingPivot hlam data hcard n -
          fiveNodeCompletionRecoveryPivot hlam data hcard (w n)| ≤
        |ratio n - ratioStar| := by
    have hw0 : 0 ≤ w n 0 := (hwSimplex n).1 0
    have hw0le : w n 0 ≤ 1 := by
      calc
        w n 0 ≤ ∑ i : Fin 5, w n i :=
          Finset.single_le_sum (fun i _ ↦ (hwSimplex n).1 i)
            (Finset.mem_univ 0)
        _ = 1 := (hwSimplex n).2
    have heq :
        fiveNodeCompletionMovingPivot hlam data hcard n -
            fiveNodeCompletionRecoveryPivot hlam data hcard (w n) =
          -(w n 0) * (ratio n - ratioStar) := by
      simp only [fiveNodeCompletionMovingPivot,
        fiveNodeCurrentRecoveryPivot, fiveNodeCompletionRecoveryPivot]
      change
        (mu 0 - w n 0 * generalMonicEval 3 (a n) (mu 0) /
            (Hn n * c)) -
          (mu 0 - w n 0 * threeStepLimitEval data.cEven (mu 0) /
            (data.energy * c)) = _
      dsimp only [ratio, ratioStar]
      ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hw0]
    exact mul_le_of_le_one_left (abs_nonneg _) hw0le
  have habsTarget : Tendsto
      (fun n ↦
        |fiveNodeCompletionMovingPivot hlam data hcard n -
          fiveNodeCompletionRecoveryPivot hlam data hcard (w n)|)
      atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      (Filter.Eventually.of_forall hbound) habsRatio
  exact (tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa [Real.norm_eq_abs] using habsTarget))

/-- The actual moving pivot has square-summable shear.  This is the exact
one-dimensional budget needed by both the distinct-gap logarithm and the
confluent reciprocal-gap correction. -/
theorem ThreeStepCompletionData.fiveNodeCompletionMovingPivot_step_sq_summable
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Summable (fun n ↦
      (fiveNodeCompletionMovingPivot hlam data hcard (n + 1) -
        fiveNodeCompletionMovingPivot hlam data hcard n) ^ 2) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  obtain ⟨delta, energy, hdelta, henergy, hwlate⟩ :=
    data.ordered_retraction_eventually_transitionCompact hlam hblock hcard
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_fiveNodeCurrentRecoveryPivot_regularCompact
      mu (orderedCompletionSpectrum_strictMono hlam data hcard).injective
      hdelta henergy
  have hwreg : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightRegularCompact mu delta energy :=
    hwlate.mono fun _ hn ↦ hn.1
  have hwregSucc : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact mu delta energy :=
    (tendsto_add_atTop_nat 1).eventually hwreg
  have hstep : Summable (fun n ↦ ‖w (n + 1) - w n‖ ^ 2) := by
    simpa only [w] using
      data.ordered_retraction_step_norm_sq_summable hlam hblock hcard
  have hmajor : Summable (fun n ↦ L ^ 2 * ‖w (n + 1) - w n‖ ^ 2) :=
    hstep.mul_left (L ^ 2)
  refine hmajor.of_norm_bounded_eventually_nat ?_
  filter_upwards [hwregSucc, hwreg] with n hn1 hn
  have hdist := hLip (w (n + 1)) hn1 (w n) hn
  have habs :
      |fiveNodeCurrentRecoveryPivot mu (w (n + 1)) -
          fiveNodeCurrentRecoveryPivot mu (w n)| ≤
        L * ‖w (n + 1) - w n‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hdist
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change
    (fiveNodeCurrentRecoveryPivot mu (w (n + 1)) -
        fiveNodeCurrentRecoveryPivot mu (w n)) ^ 2 ≤
      L ^ 2 * ‖w (n + 1) - w n‖ ^ 2
  have hsquare := pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [sq_abs, pow_two, mul_assoc, mul_left_comm, mul_comm] using hsquare

end

end ProofProject
