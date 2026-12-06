module

public import ProofProject.FiveNodeOneSidedNeutralRigidity
public import ProofProject.FiveNodeOneCrossingBarrier
public import ProofProject.RobustOneCrossing
public import ProofProject.FiveNodeJacobiKernelBridge
public import ProofProject.FiveNodeSignBounds
public import ProofProject.ThreeStepCompletionExactReturnLimits
public import ProofProject.ThreeStepCompletionRetractionPositive

@[expose] public section


/-!
# The actual five-face drift and the one-crossing bridge

This file separates the analytic part of barrier estimate from its
one-dimensional dynamical consequence. The normal-form theorem below is
coefficient-free: once an actual scalar normal has the displayed finite-mode
recurrence, positive lower bounds on its intrinsic and one-sided forcing
coefficients and the anisotropic remainder bound make one closed half-line
forward invariant. Hence the normal, and in particular the exact affine
completion-pivot drift, is eventually one-sided.

The last theorem is stated directly for the exact completion-face return
appearing in `FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero`.
Thus the hypothesis is the local analytic expansion,
not any further sequence or finite-variation argument. No division by the
sixth completion root occurs, so the interface includes endpoint and
confluent configurations.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

variable {κ : Type*} [Fintype κ]

/-- A finite-mode normal form makes the nonnegative half-line forward
invariant after a finite index. The conclusion is the exact one-crossing
alternative used by the five-node pivot argument.

The hypotheses contain no convergence assumptions: callers can
obtain the three `delta` bounds from convergence to the fixed sheet, while
this lemma performs all of the sign bookkeeping once and for all. -/
theorem eventually_oneSided_of_finite_oneSidedNormalForm
    {A zeta R remainder : ℕ → ℝ}
    {E kappa : ℕ → κ → ℝ}
    {r₀ k₀ C delta : ℝ} {N : ℕ}
    (hrec : ∀ n,
      A (n + 1) = R n * A n + (∑ i, kappa n i * E n i) + remainder n)
    (hE : ∀ n i, 0 ≤ E n i)
    (hAdelta : ∀ n, N ≤ n → |A n| ≤ delta)
    (hEdelta : ∀ n, N ≤ n → (∑ i, E n i) ≤ delta)
    (hzeta : ∀ n, N ≤ n → |zeta n| ≤ delta)
    (hR : ∀ n, N ≤ n → r₀ ≤ R n)
    (hkappa : ∀ n, N ≤ n → ∀ i, k₀ ≤ kappa n i)
    (hC : 0 ≤ C)
    (hsmallR : 2 * C * delta ≤ r₀)
    (hsmallK : 2 * C * delta ≤ k₀)
    (hremainder : ∀ n, N ≤ n →
      |remainder n| ≤ C *
        (A n ^ 2 + |A n| * (∑ i, E n i) +
          (∑ i, E n i) ^ 2 + |zeta n| * (∑ i, E n i))) :
    (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0) := by
  apply eventually_oneSided_of_oneSided_additive_recurrence
    (z := A) (multiplier := R)
    (forcing := fun n ↦ ∑ i, kappa n i * E n i)
    (xi := remainder) (N := N) hrec
  intro n hn hAn
  have hAupper : A n ≤ delta :=
    (le_abs_self (A n)).trans (hAdelta n hn)
  have hnext : 0 ≤ A (n + 1) := by
    exact fiveNode_oneSidedNormal_nonneg_of_finite_forcing
      (A := A n) (zeta := zeta n) (R := R n)
      (remainder := remainder n) (returned := A (n + 1))
      (E := E n) (kappa := kappa n)
      hAn (hE n) hAupper (hEdelta n hn) (hzeta n hn)
      (hR n hn) (hkappa n hn) hC hsmallR hsmallK
      (hremainder n hn) (hrec n)
  rw [hrec n] at hnext
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Exact unforced five-node core algebra -/

/-- A positive weight on five distinct nodes has positive canonical cubic
energy.  This is the five-node analogue of the existing six-node lemma and
is useful independently of the completion argument. -/
theorem fiveNode_threeStepWeightEnergy_pos_of_positive
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) :
    0 < threeStepWeightEnergy lam w := by
  let P := threeStepWeightPolynomial lam w
  have hP : Polynomial.IsMonicOfDegree P 3 := by
    simpa [P] using threeStepWeightPolynomial_isMonicOfDegree lam w
  have hnotall : ¬ ∀ i : Fin 5, P.eval (lam i) = 0 := by
    intro hall
    have hPzero : P = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hlam hall
      rw [hP.natDegree_eq]
      norm_num
    exact hP.monic.ne_zero hPzero
  push Not at hnotall
  obtain ⟨i, hi⟩ := hnotall
  unfold threeStepWeightEnergy cubicMonicEnergy
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hw j).le (sq_nonneg _)
  · refine ⟨i, Finset.mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero ?_)⟩
    simpa [P, threeStepWeightPolynomial_eval, threeStepWeightEval] using hi

/-- The canonical cubic energy is uniformly Lipschitz on one determinant-
safe compact.  This is the energy analogue of the coefficient lemma used by
the completion-retraction limit API. -/
theorem exists_real_lipschitz_bound_threeStepWeightEnergy_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        ∀ v ∈ threeStepWeightRegularCompact lam delta energy,
          dist (threeStepWeightEnergy lam w)
              (threeStepWeightEnergy lam v) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightRegularCompact lam hdelta)
  intro w hw
  exact (contDiffAt_threeStepWeightEnergy lam
    (threeStepWeightRegularCompact_det_ne hdelta hw)).of_le (by simp)

/-- Normalizing onto the completion face preserves the limiting even cubic
energy. -/
theorem ThreeStepCompletionData.faceRetraction_weightEnergy_tendsto
    {lam : ι → ℝ}
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Tendsto
      (fun n ↦ threeStepWeightEnergy lam
        (faceRetraction data.completion (spectralWeight (y (2 * n)))))
      atTop (nhds data.energy) := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  have hprob : ∀ n, W n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hout : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 :=
    (hout.eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ h ↦ h.le
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds (2 * 0)))
  have hdist : Tendsto (fun n ↦ dist (W n) (R n)) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hhalf] with n hn
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by
        simpa [weightOutsideMass] using hn)
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hstrong⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong' : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hdeltaEq : 2 * delta = delta₀ := by
      dsimp [delta]
      ring
    have henergyEq : 2 * energy = energy₀ := by
      dsimp [energy]
      ring
    simpa [W, hdeltaEq, henergyEq] using hstrong
  obtain ⟨N, _returnL, _hreturnL, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong' hout
  have hregular : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightRegularCompact lam delta energy ∧
        R n ∈ threeStepWeightRegularCompact lam delta energy := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨(htail k).2.1.1, (htail k).2.2.1.1⟩
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightEnergy_regularCompact
      lam hdelta (energy := energy)
  have hscaledDist : Tendsto (fun n ↦ L * dist (W n) (R n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hdist : Tendsto
      (fun n ↦ L * dist (W n) (R n)) atTop (nhds (L * 0)))
  have henergyDist : Tendsto
      (fun n ↦ dist (threeStepWeightEnergy lam (W n))
        (threeStepWeightEnergy lam (R n))) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaledDist
    filter_upwards [hregular] with n hn
    exact hLip (W n) hn.1 (R n) hn.2
  have hactual : Tendsto
      (fun n ↦ threeStepWeightEnergy lam (W n))
      atTop (nhds data.energy) := by
    simpa [W, threeStepOrbitEnergy, Function.comp_def] using
      data.energy_tendsto.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  simpa [R, W] using hactual.congr_dist henergyDist

/-- Ordered completion coordinates preserve the preceding energy limit. -/
theorem ThreeStepCompletionData.ordered_retraction_weightEnergy_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Tendsto
      (fun n ↦ threeStepWeightEnergy
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds data.energy) := by
  have hface := data.faceRetraction_weightEnergy_tendsto hblock
  have hfun :
      (fun n ↦ threeStepWeightEnergy
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n)) =
      (fun n ↦ threeStepWeightEnergy lam
        (faceRetraction data.completion (spectralWeight (y (2 * n))))) := by
    funext n
    rw [threeStepWeightEnergy_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_orderedCompletionRetraction]
  rw [hfun]
  exact hface

/-- The limiting completion equation makes the even reciprocal nodal sum
vanish. -/
theorem ThreeStepCompletionData.ordered_even_reciprocal_nodal_sum_eq_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    ∑ i : Fin 5, fiveNodeNodalWeight mu i /
      threeStepLimitEval data.cEven (mu i) = 0 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hP (i : Fin 5) : threeStepLimitEval data.cEven (mu i) ≠ 0 :=
    data.ordered_even_eval_ne_zero hlam hcard i
  calc
    (∑ i : Fin 5, fiveNodeNodalWeight mu i /
        threeStepLimitEval data.cEven (mu i)) =
        (∑ i : Fin 5, fiveNodeNodalWeight mu i *
          threeStepLimitEval data.cOdd (mu i)) / data.energy := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply (div_eq_div_iff (hP i) data.energy_pos.ne').2
      rw [← data.ordered_completion_equation hlam hcard i]
      ring
    _ = 0 := by
      rw [show (∑ i : Fin 5, fiveNodeNodalWeight mu i *
          threeStepLimitEval data.cOdd (mu i)) = 0 by
        simpa [threeStepLimitEval] using
          lagrange_five_generalMonicEval_sum_zero hmu data.cOdd]
      simp

/-- Along the actual ordered completion pseudo-orbit, the reciprocal moment
normal tends to zero.  Exact-orbit dynamics are not used: coefficient and
energy convergence plus finite-time positivity suffice. -/
theorem ThreeStepCompletionData.ordered_retraction_momentNormal_tendsto_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Tendsto
      (fun n ↦ fiveNodeMomentNormal
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n)
        (fiveNodePivot (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)))
      atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let a : ℕ → Fin 3 → ℝ := fun n ↦
    generalMonicCoefficients 3 mu (w n)
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  let S : ℕ → ℝ := fun n ↦
    ∑ i : Fin 5, fiveNodeNodalWeight mu i /
      generalMonicEval 3 (a n) (mu i)
  let H : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (w n)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k j ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
        hcard n i
  have hdet (n : ℕ) : (finiteMomentGram 3 mu (w n)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu (hw n)
  have horth (n : ℕ) : ∀ j : Fin 3,
      ∑ i : Fin 5, w n i * generalMonicEval 3 (a n) (mu i) *
        mu i ^ (j : ℕ) = 0 := by
    exact generalMonicCoefficients_orthogonal 3 mu (w n) (hdet n)
  have hHpos (n : ℕ) : 0 < H n := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive
      hmu (hw n)
  have heval : ∀ᶠ n in atTop, ∀ i : Fin 5,
      generalMonicEval 3 (a n) (mu i) ≠ 0 := by
    have h :=
      (data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard).mono (fun _ hn ↦ hn.1)
    simpa [mu, w, a, threeStepWeightEval] using h
  have hnormal : ∀ᶠ n in atTop, A n = H n * S n := by
    filter_upwards [heval] with n hn
    have hreg := fiveNodeMomentNormal_eq_regularNormal
      hmu (hw n) (horth n) (by
        simpa [H, threeStepWeightEnergy, cubicMonicEnergy,
          generalMonicEnergy] using hHpos n) hn
    simpa [A, H, S, a, fiveNodeRegularNormal, threeStepWeightEnergy,
      cubicMonicEnergy, generalMonicEnergy] using hreg
  have hcoeff : Tendsto a atTop (nhds data.cEven) := by
    simpa only [a, mu, w] using
      data.ordered_retraction_coefficients_tendsto_even
        hlam hblock hcard
  have hStendsto : Tendsto S atTop (nhds 0) := by
    have hsum : Tendsto S atTop
        (nhds (∑ i : Fin 5, fiveNodeNodalWeight mu i /
          threeStepLimitEval data.cEven (mu i))) := by
      dsimp [S]
      apply tendsto_finsetSum
      intro i _
      exact tendsto_const_nhds.div
        (by simpa [a, threeStepLimitEval] using
          tendsto_threeStepLimitEval_of_coefficients hcoeff (mu i))
        (data.ordered_even_eval_ne_zero hlam hcard i)
    simpa [mu, data.ordered_even_reciprocal_nodal_sum_eq_zero hlam hcard]
      using hsum
  have hHtendsto : Tendsto H atTop (nhds data.energy) := by
    simpa only [H, mu, w] using
      data.ordered_retraction_weightEnergy_tendsto hlam hblock hcard
  have hprod : Tendsto (fun n ↦ H n * S n) atTop (nhds 0) := by
    simpa using hHtendsto.mul hStendsto
  have heq : (fun n ↦ H n * S n) =ᶠ[atTop] A :=
    hnormal.mono fun _ hn ↦ hn.symm
  have hA : Tendsto A atTop (nhds 0) := hprod.congr' heq
  simpa only [A, mu, w] using hA

/-- Each recovered endpoint ratio along the ordered pseudo-orbit converges
to its nonzero limiting recovery value. -/
theorem ThreeStepCompletionData.ordered_retraction_recoveryRatio_tendsto
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (i : Fin 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    Tendsto
      (fun n ↦ w n i / (mu i - fiveNodePivot mu (w n)))
      atTop
      (nhds (data.energy * fiveNodeNodalWeight mu i /
        threeStepLimitEval data.cEven (mu i))) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let a : ℕ → Fin 3 → ℝ := fun n ↦
    generalMonicCoefficients 3 mu (w n)
  let H : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu (w n)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (j : Fin 5) : 0 < w n j := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k e ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k e))
        hcard n j
  have hcoeff : Tendsto a atTop (nhds data.cEven) := by
    simpa only [a, mu, w] using
      data.ordered_retraction_coefficients_tendsto_even hlam hblock hcard
  have henergy : Tendsto H atTop (nhds data.energy) := by
    simpa only [H, mu, w] using
      data.ordered_retraction_weightEnergy_tendsto hlam hblock hcard
  have hevalTendsto : Tendsto
      (fun n ↦ generalMonicEval 3 (a n) (mu i)) atTop
      (nhds (threeStepLimitEval data.cEven (mu i))) := by
    simpa [threeStepLimitEval] using
      tendsto_threeStepLimitEval_of_coefficients hcoeff (mu i)
  have hrhs : Tendsto
      (fun n ↦ H n * fiveNodeNodalWeight mu i /
        generalMonicEval 3 (a n) (mu i)) atTop
      (nhds (data.energy * fiveNodeNodalWeight mu i /
        threeStepLimitEval data.cEven (mu i))) := by
    exact (henergy.mul tendsto_const_nhds).div hevalTendsto
      (data.ordered_even_eval_ne_zero hlam hcard i)
  apply hrhs.congr'
  have heval : ∀ᶠ n in atTop, ∀ j : Fin 5,
      generalMonicEval 3 (a n) (mu j) ≠ 0 := by
    have h :=
      (data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard).mono (fun _ hn ↦ hn.1)
    simpa [mu, w, a, threeStepWeightEval] using h
  filter_upwards [heval] with n hn
  have hdet : (finiteMomentGram 3 mu (w n)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu (hw n)
  have horth : ∀ j : Fin 3,
      ∑ k : Fin 5, w n k * generalMonicEval 3 (a n) (mu k) *
        mu k ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu (w n) hdet
  have hHpos : 0 < generalMonicEnergy 3 mu (w n) (a n) := by
    simpa [a, H, threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using
        fiveNode_threeStepWeightEnergy_pos_of_positive hmu (hw n)
  have hrec := fiveNode_cubic_recovery_pivot hmu (hw n) horth hHpos i
  have hgap : mu i - fiveNodePivot mu (w n) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hrec
    exact (mul_ne_zero (hw n i).ne' (hn i)) hrec
  have hratioEq :
      w n i / (mu i - fiveNodePivot mu (w n)) =
        H n * fiveNodeNodalWeight mu i /
          generalMonicEval 3 (a n) (mu i) := by
    apply (div_eq_div_iff hgap (hn i)).2
    simpa [H, a, threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy, mul_comm, mul_left_comm, mul_assoc] using hrec
  exact hratioEq.symm

/-- The five recovered ratios have a common positive lower bound on a late
ordered-completion tail. -/
theorem ThreeStepCompletionData.ordered_retraction_eventually_ratio_lower_bound
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    ∃ s₀ : ℝ, 0 < s₀ ∧
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      ∀ᶠ n in atTop, ∀ i : Fin 5,
        s₀ ≤ |w n i / (mu i - fiveNodePivot mu (w n))| := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let L : Fin 5 → ℝ := fun i ↦
    data.energy * fiveNodeNodalWeight mu i /
      threeStepLimitEval data.cEven (mu i)
  have hLpos (i : Fin 5) : 0 < |L i| := by
    apply abs_pos.mpr
    exact div_ne_zero
      (mul_ne_zero data.energy_pos.ne'
        (fiveNode_nodalWeight_ne_zero
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective i))
      (data.ordered_even_eval_ne_zero hlam hcard i)
  let values : Finset ℝ := Finset.univ.image fun i : Fin 5 ↦ |L i|
  have hvalues : values.Nonempty :=
    ⟨|L 0|, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let m : ℝ := values.min' hvalues
  have hmpos : 0 < m := by
    have hmmem : m ∈ values := Finset.min'_mem values hvalues
    rw [Finset.mem_image] at hmmem
    obtain ⟨i, -, hi⟩ := hmmem
    rw [← hi]
    exact hLpos i
  have hmle (i : Fin 5) : m ≤ |L i| :=
    Finset.min'_le values |L i|
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨m / 2, by linarith, ?_⟩
  have hlate (i : Fin 5) : ∀ᶠ n in atTop,
      m / 2 ≤ |w n i / (mu i - fiveNodePivot mu (w n))| := by
    have hratio := data.ordered_retraction_recoveryRatio_tendsto
      hlam hblock hnonzero hcard i
    have habs := (continuous_abs.tendsto (L i)).comp (by
      simpa [mu, w, L] using hratio)
    have hnear : ∀ᶠ x : ℝ in nhds |L i|, m / 2 < x :=
      eventually_gt_nhds (lt_of_lt_of_le (by linarith) (hmle i))
    exact (habs.eventually hnear).mono fun _ hn ↦ hn.le
  simpa only [Filter.eventually_all, mu, w] using fun i ↦ hlate i

/-- The fixed limiting affine recovery slope has the correct sign relative
to the current zeroth recovery gap on a late tail. -/
theorem ThreeStepCompletionData.eventually_completionPivotSlope_div_gap_pos
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    ∀ᶠ n in atTop,
      0 < fiveNodeCompletionPivotSlope hlam data hcard /
        (mu 0 - fiveNodePivot mu (w n)) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let slope := fiveNodeCompletionPivotSlope hlam data hcard
  let L := data.energy * fiveNodeNodalWeight mu 0 /
    threeStepLimitEval data.cEven (mu 0)
  have hratio := data.ordered_retraction_recoveryRatio_tendsto
    hlam hblock hnonzero hcard 0
  have hslopeL : slope * L = 1 := by
    have hc : fiveNodeNodalWeight mu 0 ≠ 0 :=
      fiveNode_nodalWeight_ne_zero
        (orderedCompletionSpectrum_strictMono hlam data hcard).injective 0
    have hP : threeStepLimitEval data.cEven (mu 0) ≠ 0 :=
      data.ordered_even_eval_ne_zero hlam hcard 0
    change
      (threeStepLimitEval data.cEven (mu 0) /
          (data.energy * fiveNodeNodalWeight mu 0)) *
        (data.energy * fiveNodeNodalWeight mu 0 /
          threeStepLimitEval data.cEven (mu 0)) = 1
    field_simp [data.energy_pos.ne', hc, hP]
  have hprod : Tendsto
      (fun n ↦ slope *
        (w n 0 / (mu 0 - fiveNodePivot mu (w n))))
      atTop (nhds 1) := by
    have hratio' : Tendsto
        (fun n ↦ w n 0 / (mu 0 - fiveNodePivot mu (w n)))
        atTop (nhds L) := by
      simpa [mu, w, L] using hratio
    have ht : Tendsto
        (fun n ↦ slope *
          (w n 0 / (mu 0 - fiveNodePivot mu (w n))))
        atTop (nhds (slope * L)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ slope)
        atTop (nhds slope)).mul hratio'
    rw [hslopeL] at ht
    exact ht
  have hpos : ∀ᶠ n in atTop,
      0 < slope * (w n 0 / (mu 0 - fiveNodePivot mu (w n))) :=
    hprod.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [hpos] with n hn
  have hw0 : 0 < w n 0 := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k e ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k e))
        hcard n 0
  have heq : slope / (mu 0 - fiveNodePivot mu (w n)) =
      (slope * (w n 0 / (mu 0 - fiveNodePivot mu (w n)))) / w n 0 := by
    field_simp [hw0.ne']
  rw [heq]
  exact div_pos hn hw0

/-- All three scalar side conditions in the affine-drift sign identity hold
automatically on a late actual ordered-completion tail. -/
theorem ThreeStepCompletionData.eventually_ordered_retraction_affineDrift_local
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    ∀ᶠ n in atTop,
      0 < fiveNodeCompletionPivotSlope hlam data hcard /
          (mu 0 - fiveNodePivot mu (w n)) ∧
      |fiveNodePivotDisplacement mu (w n) /
          (mu 0 - fiveNodePivot mu (w n))| ≤ 1 / 2 ∧
      |fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n)) *
          (mu 0 - fiveNodePivot mu (w n))| ≤ 1 / 2 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let theta : ℕ → ℝ := fun n ↦ fiveNodePivot mu (w n)
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (theta n)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k e ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k e))
        hcard n i
  have hAtendsto : Tendsto A atTop (nhds 0) := by
    simpa only [A, theta, mu, w] using
      data.ordered_retraction_momentNormal_tendsto_zero
        hlam hblock hnonzero hcard
  have habsT : Tendsto (fun n ↦ |A n|) atTop (nhds 0) := by
    convert (continuous_abs.tendsto 0).comp hAtendsto using 1 <;>
      simp [Function.comp_def]
  obtain ⟨s₀, hs₀, hratio⟩ :=
    data.ordered_retraction_eventually_ratio_lower_bound
      hlam hblock hnonzero hcard
  have hAsmallRatio : ∀ᶠ n in atTop, |A n| < s₀ / 2 :=
    habsT.eventually (eventually_lt_nhds (div_pos hs₀ (by norm_num)))
  let M : ℝ := ∑ i : Fin 5, |mu i|
  let C : ℝ := 2 * M + 1
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  have hnode (i : Fin 5) : |mu i| ≤ M := by
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (mu j))
      (Finset.mem_univ i)
  have hxbound (n : ℕ) : |mu 0 - theta n| ≤ C := by
    have htheta : theta n ∈ Set.Icc (-M) M := by
      apply fiveNodePivot_mem_Icc hmu (hw n)
      · intro i
        exact (abs_le.mp (hnode i)).1
      · exact fun i ↦ (le_abs_self (mu i)).trans (hnode i)
    have hthetaAbs : |theta n| ≤ M := abs_le.mpr ⟨htheta.1, htheta.2⟩
    calc
      |mu 0 - theta n| ≤ |mu 0| + |theta n| := abs_sub _ _
      _ ≤ 2 * M := by nlinarith [hnode 0]
      _ ≤ C := by dsimp [C]; linarith
  have hAsmallGap : ∀ᶠ n in atTop, |A n| < 1 / (2 * C) := by
    exact habsT.eventually (eventually_lt_nhds
      (one_div_pos.mpr (mul_pos (by norm_num) hC)))
  have hslope := data.eventually_completionPivotSlope_div_gap_pos
    hlam hblock hnonzero hcard
  filter_upwards [hslope, hratio, hAsmallRatio, hAsmallGap] with
      n hs hnratio hnA hngap
  refine ⟨by simpa [mu, w] using hs, ?_, ?_⟩
  · have hbound := fiveNode_abs_pivotDisplacement_div_gap_le
      (lam := mu) (w := w n) (s0 := s₀)
      (fun j ↦ (hw n j).le) hs₀ 0 (hnratio 0)
    calc
      |fiveNodePivotDisplacement mu (w n) / (mu 0 - theta n)| ≤
          |A n| / s₀ := by
        simpa [A, theta] using hbound
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ hs₀).2
        nlinarith
  · rw [abs_mul]
    calc
      |A n| * |mu 0 - theta n| ≤ (1 / (2 * C)) * C := by
        exact mul_le_mul hngap.le (hxbound n) (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hC.ne']

/-- The one-block five-node weight map has the reciprocal recovery profile
without referring to signed spectral representatives. -/
theorem fiveNode_threeStepWeightMap_reciprocal_profile
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (i : Fin 5) :
    threeStepWeightMap lam w i =
      threeStepWeightEnergy lam w * fiveNodeNodalWeight lam i ^ 2 *
        (lam i - fiveNodePivot lam w) ^ 2 / w i := by
  let a := generalMonicCoefficients 3 lam w
  let P : Fin 5 → ℝ := fun j ↦ generalMonicEval 3 a (lam j)
  let H := threeStepWeightEnergy lam w
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have horth : ∀ j : Fin 3,
      ∑ k : Fin 5, w k * generalMonicEval 3 a (lam k) *
        lam k ^ (j : ℕ) = 0 := by
    exact generalMonicCoefficients_orthogonal 3 lam w hdet
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hrec := fiveNode_cubic_recovery_pivot hlam hw horth (by
    simpa [H, a, threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using hH)
  change w i * P i ^ 2 / H =
    H * fiveNodeNodalWeight lam i ^ 2 *
      (lam i - fiveNodePivot lam w) ^ 2 / w i
  calc
    w i * P i ^ 2 / H = (w i * P i) ^ 2 / (H * w i) := by
      field_simp [hH.ne', (hw i).ne']
    _ = (H * fiveNodeNodalWeight lam i *
          (lam i - fiveNodePivot lam w)) ^ 2 / (H * w i) := by
      rw [show w i * P i = H * fiveNodeNodalWeight lam i *
          (lam i - fiveNodePivot lam w) by
        simpa [P, H, a, threeStepWeightEnergy, cubicMonicEnergy,
          generalMonicEnergy] using hrec i]
    _ = H * fiveNodeNodalWeight lam i ^ 2 *
          (lam i - fiveNodePivot lam w) ^ 2 / w i := by
      field_simp [hH.ne', (hw i).ne']

/-- The reciprocal-weight pivot of the one-block image is shifted by the
moment-normal displacement. -/
theorem fiveNodePivot_threeStepWeightMap
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    fiveNodePivot lam (threeStepWeightMap lam w) =
      fiveNodePivot lam w + fiveNodePivotDisplacement lam w := by
  let v := threeStepWeightMap lam w
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let H := threeStepWeightEnergy lam w
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hc (i : Fin 5) : fiveNodeNodalWeight lam i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hvformula (i : Fin 5) :
      v i = H * fiveNodeNodalWeight lam i ^ 2 *
        (lam i - theta) ^ 2 / w i := by
    simpa [v, H, theta] using
      fiveNode_threeStepWeightMap_reciprocal_profile hlam hw i
  have hx (i : Fin 5) : lam i - theta ≠ 0 := by
    intro hzero
    have hi := hvformula i
    rw [hzero] at hi
    norm_num at hi
    exact (hv i).ne' hi
  have hB : 0 < B := by
    have hterm (i : Fin 5) : 0 < w i / (lam i - theta) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hx i))
    dsimp [B, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  let beta : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i ^ 2 / v i
  have hbeta (i : Fin 5) :
      beta i = w i / (H * (lam i - theta) ^ 2) := by
    dsimp [beta]
    rw [hvformula i]
    field_simp [hH.ne', (hw i).ne', hc i, hx i]
  have hden : (∑ i : Fin 5, beta i) = B / H := by
    dsimp [B, fiveNodeMomentCurvature]
    calc
      (∑ i : Fin 5, beta i) =
          ∑ i : Fin 5, w i / (H * (lam i - theta) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hbeta i
      _ = (∑ i : Fin 5, w i / (lam i - theta) ^ 2) / H := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hH.ne']
  have hnum : (∑ i : Fin 5, beta i * lam i) =
      (theta * B + A) / H := by
    calc
      (∑ i : Fin 5, beta i * lam i) =
          ∑ i : Fin 5,
            (w i / (H * (lam i - theta) ^ 2)) * lam i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hbeta i]
      _ = (theta * B + A) / H := by
        dsimp [A, B, fiveNodeMomentNormal, fiveNodeMomentCurvature]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hH.ne', hx i]
        ring
  rw [fiveNodePivot_eq_weightedMean]
  change (∑ i : Fin 5, beta i * lam i) / (∑ i : Fin 5, beta i) =
    theta + A / B
  rw [hnum, hden]
  field_simp [hH.ne', hB.ne']

/-- Exact two-block return profile for an arbitrary positive five-node
probability weight. -/
theorem fiveNode_threeStepWeightReturn_profile
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (i : Fin 5) :
    threeStepWeightReturn lam w i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w := by
  let v := threeStepWeightMap lam w
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let delta := A / B
  let H := threeStepWeightEnergy lam w
  let J := threeStepWeightEnergy lam v
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hv (j : Fin 5) : 0 < v j := by
    exact threeStepWeightMap_pos (hw j) (heval j) hH
  have hJ : 0 < J := by
    simpa [J, v] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hv
  have hc (j : Fin 5) : fiveNodeNodalWeight lam j ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam j
  have hvformula (j : Fin 5) :
      v j = H * fiveNodeNodalWeight lam j ^ 2 *
        (lam j - theta) ^ 2 / w j := by
    simpa [v, H, theta] using
      fiveNode_threeStepWeightMap_reciprocal_profile hlam hw j
  have hx (j : Fin 5) : lam j - theta ≠ 0 := by
    intro hzero
    have hj := hvformula j
    rw [hzero] at hj
    norm_num at hj
    exact (hv j).ne' hj
  have hpivot : fiveNodePivot lam v = theta + delta := by
    simpa [v, theta, delta, A, B, fiveNodePivotDisplacement] using
      fiveNodePivot_threeStepWeightMap hlam hw heval
  have hreturnRaw (j : Fin 5) : threeStepWeightReturn lam w j =
      J * fiveNodeNodalWeight lam j ^ 2 *
        (lam j - fiveNodePivot lam v) ^ 2 / v j := by
    simpa [v, J, threeStepWeightReturn] using
      fiveNode_threeStepWeightMap_reciprocal_profile hlam hv j
  have hraw (j : Fin 5) : threeStepWeightReturn lam w j =
      (J / H) * w j * (1 - delta / (lam j - theta)) ^ 2 := by
    rw [hreturnRaw j, hpivot, hvformula j]
    field_simp [hH.ne', (hw j).ne', hc j, hx j]
    ring
  have hprofile :
      (∑ j : Fin 5, w j * (1 - delta / (lam j - theta)) ^ 2) =
        fiveNodeReturnNormalization lam w := by
    simpa [delta, A, B, theta, fiveNodePivotDisplacement] using
      fiveNode_returnProfile_sum (lam := lam) hsum
  have hsumReturn : ∑ j : Fin 5, threeStepWeightReturn lam w j = 1 := by
    exact threeStepWeightReturn_sum hJ.ne'
  have hscale : (J / H) * fiveNodeReturnNormalization lam w = 1 := by
    rw [← hprofile, Finset.mul_sum]
    calc
      (∑ j : Fin 5, (J / H) *
          (w j * (1 - delta / (lam j - theta)) ^ 2)) =
          ∑ j : Fin 5, threeStepWeightReturn lam w j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hraw j]
        ring
      _ = 1 := hsumReturn
  have hN : fiveNodeReturnNormalization lam w ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hscale
    norm_num at hscale
  have hfactor : J / H = 1 / fiveNodeReturnNormalization lam w := by
    exact (eq_div_iff hN).2 hscale
  rw [hraw i, hfactor]
  change (1 / fiveNodeReturnNormalization lam w) * w i *
      (1 - delta / (lam i - theta)) ^ 2 =
    w i * (1 - delta / (lam i - theta)) ^ 2 /
      fiveNodeReturnNormalization lam w
  ring

/-- On the positive five-node chart the exact return normalization cannot
vanish.  This version does not impose a small-displacement hypothesis: it
uses the normalization of the actual second weight map. -/
theorem fiveNode_threeStepWeightReturn_normalization_ne_zero
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    fiveNodeReturnNormalization lam w ≠ 0 := by
  let v := threeStepWeightMap lam w
  have hH : 0 < threeStepWeightEnergy lam w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hv (i : Fin 5) : 0 < v i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy lam v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hlam hv
  intro hzero
  have hcoord (i : Fin 5) : threeStepWeightReturn lam w i = 0 := by
    rw [fiveNode_threeStepWeightReturn_profile hlam hw hsum heval i, hzero]
    simp
  have hsumReturn : ∑ i : Fin 5, threeStepWeightReturn lam w i = 1 := by
    exact threeStepWeightReturn_sum hJ.ne'
  rw [show (∑ i : Fin 5, threeStepWeightReturn lam w i) = 0 by
    apply Finset.sum_eq_zero
    intro i _
    exact hcoord i] at hsumReturn
  norm_num at hsumReturn

/-- Positivity of the same normalization, still without a smallness
assumption. -/
theorem fiveNode_threeStepWeightReturn_normalization_pos
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    0 < fiveNodeReturnNormalization lam w := by
  have hnonneg : 0 ≤ fiveNodeReturnNormalization lam w := by
    rw [← fiveNode_returnProfile_sum hsum]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i).le (sq_nonneg _)
  exact lt_of_le_of_ne hnonneg
    (fiveNode_threeStepWeightReturn_normalization_ne_zero
      hlam hw hsum heval).symm

/-- Exact factorization of the drift of any affine coordinate
`lambda_i - slope * w_i` under the two-block five-node return.

Writing `A` for the reciprocal moment normal, `B` for its positive
curvature, `x = lambda_i - theta`, and `r = (A / B) / x`, the factor
`2 - r - A*x` is the only correction to the leading linear drift. This is
the coefficient-free algebraic core of the completion-pivot sign
comparison. -/
theorem fiveNode_affineCoordinate_threeStepWeightReturn_sub_factor
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j : Fin 5, w j = 1)
    (heval : ∀ j, threeStepWeightEval lam w (lam j) ≠ 0)
    (i : Fin 5) (slope : ℝ) :
    let theta := fiveNodePivot lam w
    let A := fiveNodeMomentNormal lam w theta
    let B := fiveNodeMomentCurvature lam w theta
    let x := lam i - theta
    let r := (A / B) / x
    let N := fiveNodeReturnNormalization lam w
    (lam i - threeStepWeightReturn lam w i * slope) -
        (lam i - w i * slope) =
      slope * w i / N * r * (2 - r - A * x) := by
  dsimp only
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let x := lam i - theta
  let r := (A / B) / x
  let N := fiveNodeReturnNormalization lam w
  change (lam i - threeStepWeightReturn lam w i * slope) -
      (lam i - w i * slope) =
    slope * w i / N * r * (2 - r - A * x)
  have hH : 0 < threeStepWeightEnergy lam w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hv (j : Fin 5) : 0 < threeStepWeightMap lam w j := by
    exact threeStepWeightMap_pos (hw j) (heval j) hH
  have hprofile : threeStepWeightReturn lam w i =
      w i * (1 - r) ^ 2 / N := by
    simpa [theta, A, B, x, r, N, fiveNodePivotDisplacement] using
      fiveNode_threeStepWeightReturn_profile hlam hw hsum heval i
  have hx : x ≠ 0 := by
    intro hzero
    have hmap := fiveNode_threeStepWeightMap_reciprocal_profile hlam hw i
    rw [show lam i - fiveNodePivot lam w = x by rfl, hzero] at hmap
    norm_num at hmap
    exact (hv i).ne' hmap
  have hB : B ≠ 0 := by
    have hterm : 0 < w i / x ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero hx)
    have hle : w i / x ^ 2 ≤ B := by
      dsimp [B, fiveNodeMomentCurvature]
      simpa [x, theta] using
        (Finset.single_le_sum
          (fun j (_hj : j ∈ Finset.univ) ↦
            div_nonneg (hw j).le (sq_nonneg (lam j - theta)))
          (Finset.mem_univ i))
    exact (hterm.trans_le hle).ne'
  have hN : N ≠ 0 := by
    simpa [N] using
      fiveNode_threeStepWeightReturn_normalization_ne_zero
        hlam hw hsum heval
  rw [hprofile]
  have hrdef : r = (A / B) / x := rfl
  have hNdef : N = 1 - A ^ 2 / B := rfl
  have hNscalar : 1 - A ^ 2 / B ≠ 0 := by
    simpa [hNdef] using hN
  have hBA : B - A ^ 2 ≠ 0 := by
    intro hzero
    apply hNscalar
    field_simp [hB]
    simpa using hzero
  rw [hrdef, hNdef]
  field_simp [hx, hB, hNscalar, hBA]
  ring

/-- On the small late-time chart, the exact affine-coordinate drift has
exactly the sign of the reciprocal moment normal.  The slope is allowed to
have either sign; the invariant condition is that `slope / x` is positive,
as supplied by the completion recovery identity at the selected endpoint.
-/
theorem fiveNode_affineCoordinate_threeStepWeightReturn_sub_sign_iff
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ j, 0 < w j) (hsum : ∑ j : Fin 5, w j = 1)
    (heval : ∀ j, threeStepWeightEval lam w (lam j) ≠ 0)
    (i : Fin 5) (slope : ℝ)
    (hslope : 0 < slope / (lam i - fiveNodePivot lam w))
    (hrelative :
      |fiveNodePivotDisplacement lam w /
          (lam i - fiveNodePivot lam w)| ≤ 1 / 2)
    (hnormalGap :
      |fiveNodeMomentNormal lam w (fiveNodePivot lam w) *
          (lam i - fiveNodePivot lam w)| ≤ 1 / 2) :
    let drift :=
      (lam i - threeStepWeightReturn lam w i * slope) -
        (lam i - w i * slope)
    let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
    (0 ≤ drift ↔ 0 ≤ A) ∧
      (drift ≤ 0 ↔ A ≤ 0) ∧
      (drift = 0 ↔ A = 0) := by
  dsimp only
  let theta := fiveNodePivot lam w
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let x := lam i - theta
  let r := (A / B) / x
  let N := fiveNodeReturnNormalization lam w
  let correction := 2 - r - A * x
  let drift :=
    (lam i - threeStepWeightReturn lam w i * slope) -
      (lam i - w i * slope)
  change (0 ≤ drift ↔ 0 ≤ A) ∧
    (drift ≤ 0 ↔ A ≤ 0) ∧ (drift = 0 ↔ A = 0)
  have hx : x ≠ 0 := by
    intro hzero
    have : ¬ (0 : ℝ) < 0 := lt_irrefl 0
    apply this
    simpa [x, theta, hzero] using hslope
  have hBpos : 0 < B := by
    have hterm : 0 < w i / x ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero hx)
    have hle : w i / x ^ 2 ≤ B := by
      dsimp [B, fiveNodeMomentCurvature]
      simpa [x, theta] using
        (Finset.single_le_sum
          (fun j (_hj : j ∈ Finset.univ) ↦
            div_nonneg (hw j).le (sq_nonneg (lam j - theta)))
          (Finset.mem_univ i))
    exact hterm.trans_le hle
  have hNpos : 0 < N := by
    simpa [N] using fiveNode_threeStepWeightReturn_normalization_pos
      hlam hw hsum heval
  have hrUpper : r ≤ 1 / 2 := by
    exact (le_abs_self r).trans (by
      simpa [r, x, A, B, theta, fiveNodePivotDisplacement] using hrelative)
  have hAxUpper : A * x ≤ 1 / 2 := by
    exact (le_abs_self (A * x)).trans (by
      simpa [A, x, theta] using hnormalGap)
  have hcorrection : 0 < correction := by
    dsimp [correction]
    linarith
  have hfactor : drift = slope * w i / N * r * correction := by
    simpa [drift, theta, A, B, x, r, N, correction] using
      fiveNode_affineCoordinate_threeStepWeightReturn_sub_factor
        hlam hw hsum heval i slope
  let coefficient :=
    (slope / x) * (w i / N) * (1 / B) * correction
  have hcoefficient : 0 < coefficient := by
    dsimp [coefficient]
    exact mul_pos
      (mul_pos (mul_pos (by simpa [x, theta] using hslope)
        (div_pos (hw i) hNpos)) (one_div_pos.mpr hBpos))
      hcorrection
  have hdrift : drift = coefficient * A := by
    rw [hfactor]
    dsimp [coefficient, r]
    field_simp [hx, hBpos.ne', hNpos.ne']
  rw [hdrift]
  constructor
  · constructor
    · intro hprod
      by_contra hA
      have hAneg : A < 0 := lt_of_not_ge hA
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hcoefficient hAneg)
    · exact fun hA ↦ mul_nonneg hcoefficient.le hA
  · constructor
    · constructor
      · intro hprod
        by_contra hA
        have hApos : 0 < A := lt_of_not_ge hA
        exact (not_lt_of_ge hprod) (mul_pos hcoefficient hApos)
      · exact fun hA ↦ mul_nonpos_of_nonneg_of_nonpos hcoefficient.le hA
    · exact mul_eq_zero.trans (or_iff_right hcoefficient.ne')

/-! ## Completion-face specialization -/

/-- The preceding sign identity in the fixed affine recovery coordinate of
a cardinality-five completion face. -/
theorem fiveNodeCompletionRecoveryPivot_return_sub_sign_iff
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {w : Fin 5 → ℝ}
    (hw : ∀ j, 0 < w j) (hsum : ∑ j : Fin 5, w j = 1)
    (heval : ∀ j,
      threeStepWeightEval (orderedCompletionSpectrum hlam data hcard) w
        (orderedCompletionSpectrum hlam data hcard j) ≠ 0)
    (hslope : 0 < fiveNodeCompletionPivotSlope hlam data hcard /
      (orderedCompletionSpectrum hlam data hcard 0 -
        fiveNodePivot (orderedCompletionSpectrum hlam data hcard) w))
    (hrelative :
      |fiveNodePivotDisplacement
          (orderedCompletionSpectrum hlam data hcard) w /
        (orderedCompletionSpectrum hlam data hcard 0 -
          fiveNodePivot (orderedCompletionSpectrum hlam data hcard) w)| ≤
        1 / 2)
    (hnormalGap :
      |fiveNodeMomentNormal
          (orderedCompletionSpectrum hlam data hcard) w
            (fiveNodePivot (orderedCompletionSpectrum hlam data hcard) w) *
        (orderedCompletionSpectrum hlam data hcard 0 -
          fiveNodePivot (orderedCompletionSpectrum hlam data hcard) w)| ≤
        1 / 2) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let drift :=
      fiveNodeCompletionRecoveryPivot hlam data hcard
          (threeStepWeightReturn mu w) -
        fiveNodeCompletionRecoveryPivot hlam data hcard w
    let A := fiveNodeMomentNormal mu w (fiveNodePivot mu w)
    (0 ≤ drift ↔ 0 ≤ A) ∧
      (drift ≤ 0 ↔ A ≤ 0) ∧
      (drift = 0 ↔ A = 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hsign :=
    fiveNode_affineCoordinate_threeStepWeightReturn_sub_sign_iff
      hmu hw hsum heval 0
        (fiveNodeCompletionPivotSlope hlam data hcard)
        (by simpa [mu] using hslope)
        (by simpa [mu] using hrelative)
        (by simpa [mu] using hnormalGap)
  simpa only [mu, fiveNodeCompletionRecoveryPivot,
    fiveNodeCompletionPivotSlope, mul_div_assoc] using hsign

/-- The ambient drift used by the specified completion argument is exactly the
same scalar as the drift of the ordered five-coordinate return. -/
theorem fiveNodeCompletionAmbientRecoveryPivot_faceReturn_sub_eq_ordered
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (n : ℕ) :
    let v := faceRetraction data.completion (spectralWeight (y (2 * n)))
    let w := orderedCompletionRetraction hlam data hcard n
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
          (threeStepWeightReturn lam v) -
        fiveNodeCompletionAmbientRecoveryPivot hlam data hcard v =
      fiveNodeCompletionRecoveryPivot hlam data hcard
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam data hcard) w) -
        fiveNodeCompletionRecoveryPivot hlam data hcard w := by
  dsimp only
  rw [← fiveNodeCompletionAmbientRecoveryPivot_orderedExtension
      hlam data hcard
        (threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)),
    ← fiveNodeCompletionAmbientRecoveryPivot_orderedExtension
      hlam data hcard (orderedCompletionRetraction hlam data hcard n),
    orderedCompletionExtension_threeStepWeightReturn,
    orderedCompletionExtension_orderedCompletionRetraction]

/-- Once the three elementary scalar factors in the exact affine drift are
eventually positive/small, eventual one-sidedness of the reciprocal moment
normal is exactly the missing dynamical input.  All positivity, simplex, and
nonvanishing hypotheses below are discharged from the actual completion
orbit. -/
theorem fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hlocal :
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      ∀ᶠ n in atTop,
        0 < fiveNodeCompletionPivotSlope hlam data hcard /
            (mu 0 - fiveNodePivot mu (w n)) ∧
        |fiveNodePivotDisplacement mu (w n) /
            (mu 0 - fiveNodePivot mu (w n))| ≤ 1 / 2 ∧
        |fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n)) *
            (mu 0 - fiveNodePivot mu (w n))| ≤ 1 / 2)
    (horiented :
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let A : ℕ → ℝ := fun n ↦
        fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
      (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0)) :
    FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
      hlam data hcard := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  let drift : ℕ → ℝ := fun n ↦
    fiveNodeCompletionRecoveryPivot hlam data hcard
        (threeStepWeightReturn mu (w n)) -
      fiveNodeCompletionRecoveryPivot hlam data hcard (w n)
  have heval : ∀ᶠ n in atTop, ∀ i : Fin 5,
      threeStepWeightEval mu (w n) (mu i) ≠ 0 := by
    simpa only [mu, w] using
      (data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard).mono (fun _ hn ↦ hn.1)
  have hsign : ∀ᶠ n in atTop,
      (0 ≤ drift n ↔ 0 ≤ A n) ∧
        (drift n ≤ 0 ↔ A n ≤ 0) := by
    filter_upwards [hlocal, heval] with n hn hne
    have hwpos : ∀ j, 0 < w n j := by
      intro j
      simpa [w] using
        data.ordered_retraction_pos_of_spectralWeight_ne_zero
          hlam (fun k i ↦ by
            simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k i))
          hcard n j
    have hsimplex : w n ∈ stdSimplex ℝ (Fin 5) := by
      simpa [w] using orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) n
    have hs := fiveNodeCompletionRecoveryPivot_return_sub_sign_iff
      hlam data hcard hwpos hsimplex.2 hne
        (by simpa [mu, w] using hn.1)
        (by simpa [mu, w] using hn.2.1)
        (by simpa [mu, w] using hn.2.2)
    simpa only [mu, w, A, drift] using And.intro hs.1 hs.2.1
  have horiented' :
      (∀ᶠ n in atTop, 0 ≤ drift n) ∨
        (∀ᶠ n in atTop, drift n ≤ 0) := by
    rcases horiented with hA | hA
    · left
      filter_upwards [hA, hsign] with n hn hs
      exact hs.1.mpr hn
    · right
      filter_upwards [hA, hsign] with n hn hs
      exact hs.2.mpr hn
  have hambient (n : ℕ) :
      fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
            (threeStepWeightReturn lam
              (faceRetraction data.completion
                (spectralWeight (y (2 * n))))) -
          fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
            (faceRetraction data.completion
              (spectralWeight (y (2 * n)))) = drift n := by
    simpa only [mu, w, drift] using
      fiveNodeCompletionAmbientRecoveryPivot_faceReturn_sub_eq_ordered
        hlam data hcard n
  rcases horiented' with hpos | hneg
  · left
    filter_upwards [hpos] with n hn
    rw [hambient n]
    exact hn
  · right
    filter_upwards [hneg] with n hn
    rw [hambient n]
    exact hn

/-- Actual-orbit version of the preceding bridge: all local scalar
conditions are now discharged, so only eventual one-sidedness of the
reciprocal moment normal remains. -/
theorem fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (horiented :
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let A : ℕ → ℝ := fun n ↦
        fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
      (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0)) :
    FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
      hlam data hcard := by
  exact fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormal
    hlam hblock hnonzero data hcard
      (data.eventually_ordered_retraction_affineDrift_local
        hlam hblock hnonzero hcard)
      horiented

/-- Eventual orientation of the moment normal on a five-node completion. -/
def FiveNodeCompletionMomentNormalEventuallyOriented
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0)

/-- On the actual positive cardinality-five completion tail, orientation of
the specified affine-pivot drift is equivalent to orientation of the reciprocal
moment normal. Hence no further scalar smallness, endpoint, normalization,
or reindexing issue remains between barrier estimate and the pivot proof. -/
theorem fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_iff_momentNormal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
        hlam data hcard ↔
      FiveNodeCompletionMomentNormalEventuallyOriented hlam data hcard := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  let drift : ℕ → ℝ := fun n ↦
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (threeStepWeightReturn lam
          (faceRetraction data.completion (spectralWeight (y (2 * n))))) -
      fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (faceRetraction data.completion (spectralWeight (y (2 * n))))
  have hlocal := data.eventually_ordered_retraction_affineDrift_local
    hlam hblock hnonzero hcard
  have heval : ∀ᶠ n in atTop, ∀ i : Fin 5,
      threeStepWeightEval mu (w n) (mu i) ≠ 0 := by
    simpa only [mu, w] using
      (data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard).mono (fun _ hn ↦ hn.1)
  have hsign : ∀ᶠ n in atTop,
      (0 ≤ drift n ↔ 0 ≤ A n) ∧
        (drift n ≤ 0 ↔ A n ≤ 0) := by
    filter_upwards [hlocal, heval] with n hn hne
    have hwpos : ∀ j, 0 < w n j := by
      intro j
      simpa [w] using
        data.ordered_retraction_pos_of_spectralWeight_ne_zero
          hlam (fun k i ↦ by
            simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k i))
          hcard n j
    have hsimplex : w n ∈ stdSimplex ℝ (Fin 5) := by
      simpa [w] using orderedCompletionRetraction_mem_stdSimplex_of_nonzero
        hlam hnonzero data hcard (by norm_num) n
    have hs := fiveNodeCompletionRecoveryPivot_return_sub_sign_iff
      hlam data hcard hwpos hsimplex.2 hne
        (by simpa [mu, w] using hn.1)
        (by simpa [mu, w] using hn.2.1)
        (by simpa [mu, w] using hn.2.2)
    have hamb :=
      fiveNodeCompletionAmbientRecoveryPivot_faceReturn_sub_eq_ordered
        hlam data hcard n
    have hamb' : drift n =
        fiveNodeCompletionRecoveryPivot hlam data hcard
            (threeStepWeightReturn mu (w n)) -
          fiveNodeCompletionRecoveryPivot hlam data hcard (w n) := by
      simpa only [drift, mu, w] using hamb
    rw [hamb']
    simpa only [mu, w, A] using And.intro hs.1 hs.2.1
  constructor
  · intro hdrift
    have hd : (∀ᶠ n in atTop, 0 ≤ drift n) ∨
        (∀ᶠ n in atTop, drift n ≤ 0) := by
      simpa only [FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero,
        drift] using hdrift
    have hA : (∀ᶠ n in atTop, 0 ≤ A n) ∨
        (∀ᶠ n in atTop, A n ≤ 0) := by
      rcases hd with hp | hn
      · left
        filter_upwards [hp, hsign] with n hpn hs
        exact hs.1.mp hpn
      · right
        filter_upwards [hn, hsign] with n hnn hs
        exact hs.2.mp hnn
    simpa only [FiveNodeCompletionMomentNormalEventuallyOriented,
      mu, w, A] using hA
  · intro hA
    apply
      fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
        hlam hblock hnonzero data hcard
    simpa only [FiveNodeCompletionMomentNormalEventuallyOriented,
      mu, w, A] using hA

/-- Consequently, the one-sided-neutral case is reduced to the single
scalar assertion that its reciprocal moment normal is eventually one-sided.
This is strictly narrower than assuming orientation of the target pivot
drift itself. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_momentNormal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ)
    (horiented : FiveNodeCompletionNeutralIndicesOneSided data alpha →
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let A : ℕ → ℝ := fun n ↦
        fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
      (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0)) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  apply fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_atZeroDrift
    hlam hblock hnonzero data hcard alpha
  intro honeSided
  exact
    fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
      hlam hblock hnonzero data hcard (horiented honeSided)

/-- Orbit bridge. Here `normal` is *definitionally* the exact
affine-pivot drift of the ordered five-face return. Supplying its finite-mode
normal form therefore proves the unshifted orientation proposition without
an additional comparison theorem.

This is the narrowest directly usable local theorem between the analytic
chart calculation and `FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity`.
-/
theorem fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_finiteNormalForm
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {κ : Type*} [Fintype κ]
    {zeta R remainder : ℕ → ℝ}
    {E kappa : ℕ → κ → ℝ}
    {r₀ k₀ C delta : ℝ} {N : ℕ}
    (hrec :
      let v : ℕ → ι → ℝ := fun n ↦
        faceRetraction data.completion (spectralWeight (y (2 * n)))
      let normal : ℕ → ℝ := fun n ↦
        fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
            (threeStepWeightReturn lam (v n)) -
          fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
      ∀ n, normal (n + 1) =
        R n * normal n + (∑ i, kappa n i * E n i) + remainder n)
    (hE : ∀ n i, 0 ≤ E n i)
    (hAdelta :
      let v : ℕ → ι → ℝ := fun n ↦
        faceRetraction data.completion (spectralWeight (y (2 * n)))
      let normal : ℕ → ℝ := fun n ↦
        fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
            (threeStepWeightReturn lam (v n)) -
          fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
      ∀ n, N ≤ n → |normal n| ≤ delta)
    (hEdelta : ∀ n, N ≤ n → (∑ i, E n i) ≤ delta)
    (hzeta : ∀ n, N ≤ n → |zeta n| ≤ delta)
    (hR : ∀ n, N ≤ n → r₀ ≤ R n)
    (hkappa : ∀ n, N ≤ n → ∀ i, k₀ ≤ kappa n i)
    (hC : 0 ≤ C)
    (hsmallR : 2 * C * delta ≤ r₀)
    (hsmallK : 2 * C * delta ≤ k₀)
    (hremainder :
      let v : ℕ → ι → ℝ := fun n ↦
        faceRetraction data.completion (spectralWeight (y (2 * n)))
      let normal : ℕ → ℝ := fun n ↦
        fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
            (threeStepWeightReturn lam (v n)) -
          fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
      ∀ n, N ≤ n →
        |remainder n| ≤ C *
          (normal n ^ 2 + |normal n| * (∑ i, E n i) +
            (∑ i, E n i) ^ 2 + |zeta n| * (∑ i, E n i))) :
    FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero
      hlam data hcard := by
  let v : ℕ → ι → ℝ := fun n ↦
    faceRetraction data.completion (spectralWeight (y (2 * n)))
  let normal : ℕ → ℝ := fun n ↦
    fiveNodeCompletionAmbientRecoveryPivot hlam data hcard
        (threeStepWeightReturn lam (v n)) -
      fiveNodeCompletionAmbientRecoveryPivot hlam data hcard (v n)
  have horiented :
      (∀ᶠ n in atTop, 0 ≤ normal n) ∨
        (∀ᶠ n in atTop, normal n ≤ 0) := by
    apply eventually_oneSided_of_finite_oneSidedNormalForm
      (A := normal) (zeta := zeta) (R := R) (remainder := remainder)
      (E := E) (kappa := kappa) (r₀ := r₀) (k₀ := k₀)
      (C := C) (delta := delta) (N := N)
    · simpa only [v, normal] using hrec
    · exact hE
    · simpa only [v, normal] using hAdelta
    · exact hEdelta
    · exact hzeta
    · exact hR
    · exact hkappa
    · exact hC
    · exact hsmallR
    · exact hsmallK
    · simpa only [v, normal] using hremainder
  simpa only [FiveNodeCompletionExactPivotDriftEventuallyOrientedAtZero,
    v, normal] using horiented

end

end ProofProject
