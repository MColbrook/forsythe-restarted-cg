module

public import ProofProject.SixNodeNeutralCocycleRootLobes
public import ProofProject.CocycleContradiction

@[expose] public section


/-!
# Paired neutral-cocycle exclusion at a six-node cluster

A positive linear combination of two individually nondecreasing direct
Lagrange cocycles is again nondecreasing. If its combined coefficients are
nonnegative at every vanishing core coordinate, then along a cluster
subsequence the disappearing external masses force the combined logarithm
to minus infinity, a contradiction. This is the abstract compact form of
the outer-corner argument in the six-node estimates.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000

/-- Two positive neutral cocycles cannot have a cluster point at which every
vanishing completion coordinate has nonnegative combined exponent. -/
theorem sixNode_two_neutral_cluster_impossible_of_combined_nonneg_at_zeros
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {externalLeft externalRight : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex data externalLeft)
    (hneutralRight : ThreeStepCompletionNeutralIndex data externalRight)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hcombined : ∀ i ∈ data.completion,
      orderedCompletionExtension hlam data hcard w i = 0 →
        0 ≤ p * sixNodeCompletionLagrangeCoeff
              lam data.completion externalLeft i +
          q * sixNodeCompletionLagrangeCoeff
              lam data.completion externalRight i) :
    False := by
  let S := data.completion
  let betaLeft : ι → ℝ :=
    sixNodeCompletionLagrangeCoeff lam S externalLeft
  let betaRight : ι → ℝ :=
    sixNodeCompletionLagrangeCoeff lam S externalRight
  let gamma : ι → ℝ := fun i ↦ p * betaLeft i + q * betaRight i
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let JLeft : ℕ → ℝ := fun n ↦
    sixNodeCompletionNeutralLogCocycle lam S externalLeft (W n)
  let JRight : ℕ → ℝ := fun n ↦
    sixNodeCompletionNeutralLogCocycle lam S externalRight (W n)
  let J : ℕ → ℝ := fun n ↦ p * JLeft n + q * JRight n
  let wFull : ι → ℝ := orderedCompletionExtension hlam data hcard w
  have hLeftMono : ∀ᶠ n in atTop, 0 ≤ JLeft (n + 1) - JLeft n := by
    simpa [JLeft, W, S] using
      sixNodeCompletionNeutralLogCocycle_eventually_nonneg_increment
        hlam hblock hnonzero data hcard hneutralLeft
  have hRightMono : ∀ᶠ n in atTop, 0 ≤ JRight (n + 1) - JRight n := by
    simpa [JRight, W, S] using
      sixNodeCompletionNeutralLogCocycle_eventually_nonneg_increment
        hlam hblock hnonzero data hcard hneutralRight
  have hJmono : ∀ᶠ n in atTop, 0 ≤ J (n + 1) - J n := by
    filter_upwards [hLeftMono, hRightMono] with n hleft hright
    have hp' : 0 ≤ p * (JLeft (n + 1) - JLeft n) :=
      mul_nonneg hp.le hleft
    have hq' : 0 ≤ q * (JRight (n + 1) - JRight n) :=
      mul_nonneg hq.le hright
    dsimp [J]
    linarith
  obtain ⟨phi, hphi, hwFull⟩ :=
    orderedCompletionRetraction_mapClusterPt_fullWeight
      hlam hblock data hcard hw
  have hLeftOutside : externalLeft ∉ S := by
    simpa [S] using hneutralLeft.not_mem_completion
  have hRightOutside : externalRight ∉ S := by
    simpa [S] using hneutralRight.not_mem_completion
  have hLeftZero : wFull externalLeft = 0 := by
    simpa [wFull, S] using
      orderedCompletionExtension_eq_zero_of_not_mem
        hlam data hcard w hLeftOutside
  have hRightZero : wFull externalRight = 0 := by
    simpa [wFull, S] using
      orderedCompletionExtension_eq_zero_of_not_mem
        hlam data hcard w hRightOutside
  have hLeftTendsto : Tendsto (fun n ↦ W (phi n) externalLeft)
      atTop (nhds 0) := by
    have h := tendsto_pi_nhds.1 hwFull externalLeft
    simpa [W, wFull, hLeftZero] using h
  have hRightTendsto : Tendsto (fun n ↦ W (phi n) externalRight)
      atTop (nhds 0) := by
    have h := tendsto_pi_nhds.1 hwFull externalRight
    simpa [W, wFull, hRightZero] using h
  have hLeftLog : Tendsto
      (fun n ↦ Real.log (W (phi n) externalLeft)) atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hLeftTendsto,
      Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * phi n) externalLeft)⟩
  have hRightLog : Tendsto
      (fun n ↦ Real.log (W (phi n) externalRight)) atTop atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hRightTendsto,
      Eventually.of_forall fun n ↦
        sq_pos_of_ne_zero (hnonzero (2 * phi n) externalRight)⟩
  have hbase : Tendsto
      (fun n ↦ p * Real.log (W (phi n) externalLeft) +
        q * Real.log (W (phi n) externalRight)) atTop atBot :=
    (hLeftLog.const_mul_atBot hp).atBot_add_atBot
      (hRightLog.const_mul_atBot hq)
  have hcoreTerm (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ gamma i * Real.log (W (phi n) i)) atTop atBot ∨
        ∃ a : ℝ, Tendsto
          (fun n ↦ gamma i * Real.log (W (phi n) i)) atTop (nhds a) := by
    have hiTendsto : Tendsto (fun n ↦ W (phi n) i) atTop
        (nhds (wFull i)) := by
      simpa [W, wFull] using tendsto_pi_nhds.1 hwFull i
    have hiNonneg : 0 ≤ wFull i := by
      apply ge_of_tendsto hiTendsto
      exact Eventually.of_forall fun n ↦ sq_nonneg _
    by_cases hzero : wFull i = 0
    · have hgamma : 0 ≤ gamma i := by
        simpa [gamma, betaLeft, betaRight, S, wFull] using
          hcombined i (by simpa [S] using hi) (by simpa [wFull] using hzero)
      have hlog : Tendsto (fun n ↦ Real.log (W (phi n) i))
          atTop atBot := by
        apply Real.tendsto_log_nhdsGT_zero.comp
        exact tendsto_nhdsWithin_iff.mpr ⟨by simpa [hzero] using hiTendsto,
          Eventually.of_forall fun n ↦
            sq_pos_of_ne_zero (hnonzero (2 * phi n) i)⟩
      rcases hgamma.eq_or_lt with hgammaZero | hgammaPos
      · right
        refine ⟨0, ?_⟩
        have hgammaZero' : gamma i = 0 := hgammaZero.symm
        simpa [hgammaZero'] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ))
            atTop (nhds 0))
      · left
        exact hlog.const_mul_atBot hgammaPos
    · have hiPos : 0 < wFull i := lt_of_le_of_ne hiNonneg (Ne.symm hzero)
      right
      refine ⟨gamma i * Real.log (wFull i), ?_⟩
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_log hiPos.ne').tendsto.comp hiTendsto)
  have hbot : Tendsto (fun n ↦ J (phi n)) atTop atBot := by
    have h := tendsto_atBot_add_finset_of_atBot_or_finite
      (S := S) hbase hcoreTerm
    have heq : (fun n ↦ J (phi n)) = fun n ↦
        p * Real.log (W (phi n) externalLeft) +
          q * Real.log (W (phi n) externalRight) +
        ∑ i ∈ S, gamma i * Real.log (W (phi n) i) := by
      funext n
      simp only [J, JLeft, JRight,
        sixNodeCompletionNeutralLogCocycle,
        threeStepWeightedLogCocycle, gamma, betaLeft, betaRight,
        ]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      ring
    rw [heq]
    exact h
  exact false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
    hJmono hphi hbot

/-- For one left-lobe and one right-lobe neutral point, there is a positive
linear combination of their cardinal rows which is strictly positive at the
two outer-corner faces (zero-based indices `1` and `4`). The determinant is
the cross-ratio inequality in the six-node estimates, written without divisions
in the chosen coefficients. -/
theorem sixNode_exists_positive_combination_outerLobe_coeffs
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {hLeft hRight : ℝ}
    (hhLeft : hLeft ∈ Ioo (mu 0) (mu 1))
    (hhRight : hRight ∈ Ioo (mu 4) (mu 5))
    (hnodal : (sixNodeNodalPolynomial mu).eval hLeft =
      (sixNodeNodalPolynomial mu).eval hRight) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
      0 < p * sixNodeLagrangeCoeff mu hLeft 1 +
        q * sixNodeLagrangeCoeff mu hRight 1 ∧
      0 < p * sixNodeLagrangeCoeff mu hLeft 4 +
        q * sixNodeLagrangeCoeff mu hRight 4 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  let l1 := sixNodeLagrangeCoeff mu hLeft 1
  let r1 := sixNodeLagrangeCoeff mu hRight 1
  let l4 := sixNodeLagrangeCoeff mu hLeft 4
  let r4 := sixNodeLagrangeCoeff mu hRight 4
  let DLeft := (sixNodeNodalPolynomial mu).eval hLeft
  let c1 := sixNodeNodalWeight mu 1
  let c4 := sixNodeNodalWeight mu 4
  have hDLeft : DLeft < 0 := by
    simpa [DLeft] using sixNodeNodalPolynomial_neg_on_leftLobe
      ⟨h01, h12, h23, h34, h45⟩ hhLeft
  have hc1 : 0 < c1 := by
    simpa [c1] using sixNodeNodalWeight_one_pos
      ⟨h01, h12, h23, h34, h45⟩
  have hc4 : c4 < 0 := by
    simpa [c4] using sixNodeNodalWeight_four_neg
      ⟨h01, h12, h23, h34, h45⟩
  have hLeft1 : hLeft < mu 1 := hhLeft.2
  have hLeft4 : hLeft < mu 4 :=
    lt_trans (lt_trans (lt_trans hLeft1 h12) h23) h34
  have hRight1 : mu 1 < hRight :=
    lt_trans (lt_trans (lt_trans h12 h23) h34) hhRight.1
  have hRight4 : mu 4 < hRight := hhRight.1
  have hl1 : 0 < l1 := by
    rw [show l1 = DLeft * (c1 * (hLeft - mu 1)⁻¹) by
      simp only [l1, DLeft, c1]
      exact sixNodeLagrangeCoeff_eq_nodal_eval_mul 1 (ne_of_lt hLeft1)]
    exact mul_pos_of_neg_of_neg hDLeft
      (mul_neg_of_pos_of_neg hc1 (inv_lt_zero.mpr (sub_neg.mpr hLeft1)))
  have hr1 : r1 < 0 := by
    rw [show r1 = DLeft * (c1 * (hRight - mu 1)⁻¹) by
      simp only [r1]
      rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 1
        (ne_of_gt hRight1), ← hnodal]]
    exact mul_neg_of_neg_of_pos hDLeft
      (mul_pos hc1 (inv_pos.mpr (sub_pos.mpr hRight1)))
  have hl4 : l4 < 0 := by
    rw [show l4 = DLeft * (c4 * (hLeft - mu 4)⁻¹) by
      simp only [l4, DLeft, c4]
      exact sixNodeLagrangeCoeff_eq_nodal_eval_mul 4 (ne_of_lt hLeft4)]
    exact mul_neg_of_neg_of_pos hDLeft
      (mul_pos_of_neg_of_neg hc4 (inv_lt_zero.mpr (sub_neg.mpr hLeft4)))
  have hr4 : 0 < r4 := by
    rw [show r4 = DLeft * (c4 * (hRight - mu 4)⁻¹) by
      simp only [r4]
      rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 4
        (ne_of_gt hRight4), ← hnodal]]
    exact mul_pos_of_neg_of_neg hDLeft
      (mul_neg_of_neg_of_pos hc4 (inv_pos.mpr (sub_pos.mpr hRight4)))
  have ha : mu 1 - hLeft ≠ 0 := (sub_pos.mpr hLeft1).ne'
  have hb : hRight - mu 1 ≠ 0 := (sub_pos.mpr hRight1).ne'
  have hc : mu 4 - hLeft ≠ 0 := (sub_pos.mpr hLeft4).ne'
  have hd : hRight - mu 4 ≠ 0 := (sub_pos.mpr hRight4).ne'
  have hdetEq : l1 * r4 - r1 * l4 =
      DLeft ^ 2 * c1 * (-c4) * (hRight - hLeft) * (mu 4 - mu 1) /
        ((mu 1 - hLeft) * (hRight - mu 1) *
          (mu 4 - hLeft) * (hRight - mu 4)) := by
    rw [show l1 = DLeft * (c1 * (hLeft - mu 1)⁻¹) by
      simp only [l1, DLeft, c1]
      exact sixNodeLagrangeCoeff_eq_nodal_eval_mul 1 (ne_of_lt hLeft1),
      show r1 = DLeft * (c1 * (hRight - mu 1)⁻¹) by
        simp only [r1]
        rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 1
          (ne_of_gt hRight1), ← hnodal],
      show l4 = DLeft * (c4 * (hLeft - mu 4)⁻¹) by
        simp only [l4, DLeft, c4]
        exact sixNodeLagrangeCoeff_eq_nodal_eval_mul 4 (ne_of_lt hLeft4),
      show r4 = DLeft * (c4 * (hRight - mu 4)⁻¹) by
        simp only [r4]
        rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 4
          (ne_of_gt hRight4), ← hnodal]]
    field_simp [ha, hb, hc, hd,
      sub_ne_zero.mpr (ne_of_lt hLeft1),
      sub_ne_zero.mpr (ne_of_gt hRight1),
      sub_ne_zero.mpr (ne_of_lt hLeft4),
      sub_ne_zero.mpr (ne_of_gt hRight4)]
    ring
  have hdet : 0 < l1 * r4 - r1 * l4 := by
    rw [hdetEq]
    have hDsq : 0 < DLeft ^ 2 := sq_pos_of_ne_zero hDLeft.ne
    have hc4pos : 0 < -c4 := neg_pos.mpr hc4
    have hRightLeft : hLeft < hRight :=
      lt_trans (lt_trans (lt_trans (lt_trans hLeft1 h12) h23) h34)
        hhRight.1
    have h14 : mu 1 < mu 4 := lt_trans (lt_trans h12 h23) h34
    have hnum : 0 <
        DLeft ^ 2 * c1 * (-c4) * (hRight - hLeft) * (mu 4 - mu 1) :=
      mul_pos
        (mul_pos
          (mul_pos (mul_pos hDsq hc1) hc4pos)
            (sub_pos.mpr hRightLeft))
        (sub_pos.mpr h14)
    have hden : 0 <
        (mu 1 - hLeft) * (hRight - mu 1) *
          (mu 4 - hLeft) * (hRight - mu 4) :=
      mul_pos
        (mul_pos
          (mul_pos (sub_pos.mpr hLeft1) (sub_pos.mpr hRight1))
          (sub_pos.mpr hLeft4))
        (sub_pos.mpr hRight4)
    exact div_pos hnum hden
  let p := -r1 + r4
  let q := l1 - l4
  have hp : 0 < p := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · rw [show p * l1 + q * r1 = l1 * r4 - r1 * l4 by
      dsimp [p, q]
      ring]
    exact hdet
  · rw [show p * l4 + q * r4 = l1 * r4 - r1 * l4 by
      dsimp [p, q]
      ring]
    exact hdet

/-- The two outer root faces (zero-based weights `1` and `4`) cannot occur at
a common cluster point when a neutral mode persists in each outer lobe. -/
theorem ThreeStepCompletionData.sixNode_two_neutral_outer_faces_cluster_impossible
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {externalLeft externalRight : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex data externalLeft)
    (hneutralRight : ThreeStepCompletionNeutralIndex data externalRight)
    (hleftLobe : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hrightLobe : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw1 : w 1 = 0) (hw4 : w 4 = 0) :
    False := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hnodalLeft := data.ordered_sixNode_nodal_eval_neutral
    hlam hcard hneutralLeft
  have hnodalRight := data.ordered_sixNode_nodal_eval_neutral
    hlam hcard hneutralRight
  have hnodal : (sixNodeNodalPolynomial mu).eval (lam externalLeft) =
      (sixNodeNodalPolynomial mu).eval (lam externalRight) := by
    simpa [mu] using hnodalLeft.trans hnodalRight.symm
  obtain ⟨p, q, hp, hq, hgamma1, hgamma4⟩ :=
    sixNode_exists_positive_combination_outerLobe_coeffs
      hord (by simpa [mu] using hleftLobe)
        (by simpa [mu] using hrightLobe) hnodal
  obtain ⟨rho, hrho, sigma, hsigma, hzeroRoot⟩ :=
    data.exists_ordered_sixNode_cluster_rootPair_and_zero_iff
      hlam hblock hnonzero hcard hw
  have hrhoLower : mu 1 ≤ rho := by simpa [mu] using hrho.1
  have hrhoUpper : rho ≤ mu 2 := by simpa [mu] using hrho.2
  have hsigmaLower : mu 3 ≤ sigma := by simpa [mu] using hsigma.1
  have hsigmaUpper : sigma ≤ mu 4 := by simpa [mu] using hsigma.2
  have h12 : mu 1 < mu 2 := hstrict (by decide)
  have h23 : mu 2 < mu 3 := hstrict (by decide)
  have h34 : mu 3 < mu 4 := hstrict (by decide)
  have hrhoEq : rho = mu 1 := by
    rcases (hzeroRoot 1).mp hw1 with h1rho | h1sigma
    · exact h1rho.symm
    · have : mu 1 < sigma :=
        lt_of_lt_of_le (lt_trans h12 h23) hsigmaLower
      exact False.elim (this.ne h1sigma)
  have hsigmaEq : sigma = mu 4 := by
    rcases (hzeroRoot 4).mp hw4 with h4rho | h4sigma
    · have : rho < mu 4 :=
        lt_trans (lt_of_le_of_lt hrhoUpper h23) h34
      exact False.elim (this.ne' h4rho)
    · exact h4sigma.symm
  have hzeroFaces (j : Fin 6) (hj : w j = 0) : j = 1 ∨ j = 4 := by
    rcases (hzeroRoot j).mp hj with hjrho | hjsigma
    · left
      apply hord.injective
      simpa [hrhoEq] using hjrho
    · right
      apply hord.injective
      simpa [hsigmaEq] using hjsigma
  apply sixNode_two_neutral_cluster_impossible_of_combined_nonneg_at_zeros
    hlam hblock hnonzero data hcard hneutralLeft hneutralRight hw hp hq
  intro i hi hzeroFull
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let j : Fin 6 := e.symm ⟨i, hi⟩
  have hej : e j = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
  have hindex : (e j : ι) = i := congrArg Subtype.val hej
  have hzeroOrdered : w j = 0 := by
    calc
      w j = orderedCompletionExtension hlam data hcard w (e j) :=
        (orderedCompletionExtension_orderedIndex hlam data hcard w j).symm
      _ = orderedCompletionExtension hlam data hcard w i := by rw [hindex]
      _ = 0 := hzeroFull
  have hcoeffLeft :
      sixNodeCompletionLagrangeCoeff lam data.completion externalLeft i =
        sixNodeLagrangeCoeff mu (lam externalLeft) j := by
    have h := sixNodeCompletionLagrangeCoeff_orderedIndex
      hlam data hcard externalLeft j
    rw [← hindex]
    simpa [mu] using h
  have hcoeffRight :
      sixNodeCompletionLagrangeCoeff lam data.completion externalRight i =
        sixNodeLagrangeCoeff mu (lam externalRight) j := by
    have h := sixNodeCompletionLagrangeCoeff_orderedIndex
      hlam data hcard externalRight j
    rw [← hindex]
    simpa [mu] using h
  rw [hcoeffLeft, hcoeffRight]
  rcases hzeroFaces j hzeroOrdered with hj | hj
  · simpa only [hj] using hgamma1.le
  · simpa only [hj] using hgamma4.le

/-- With one persistent neutral mode in each outer lobe, every six-node
completion cluster lies at the inner corner: zero-based faces `2` and `3`.
This combines the two rows with the paired outer-corner exclusion. -/
theorem ThreeStepCompletionData.sixNode_two_outer_neutral_cluster_inner_faces
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {externalLeft externalRight : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex data externalLeft)
    (hneutralRight : ThreeStepCompletionNeutralIndex data externalRight)
    (hleftLobe : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hrightLobe : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    w 2 = 0 ∧ w 3 = 0 := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have h12 : mu 1 < mu 2 := hstrict (by decide)
  have h34 : mu 3 < mu 4 := hstrict (by decide)
  have hLeftAlt := sixNode_neutral_cluster_lobe_alternatives
    hlam hblock hnonzero data hcard hneutralLeft hw
  have hRightAlt := sixNode_neutral_cluster_lobe_alternatives
    hlam hblock hnonzero data hcard hneutralRight hw
  have hLeftZero : w 2 = 0 ∨ w 4 = 0 := by
    rcases hLeftAlt with h | h | h
    · exact h.2
    · exfalso
      have : lam externalLeft < mu 1 := by simpa [mu] using hleftLobe.2
      have : mu 2 < lam externalLeft := by simpa [mu] using h.1.1
      linarith
    · exfalso
      have : lam externalLeft < mu 1 := by simpa [mu] using hleftLobe.2
      have h14 : mu 1 < mu 4 := by
        exact lt_trans (lt_trans h12 (hstrict (by decide))) h34
      have : mu 4 < lam externalLeft := by simpa [mu] using h.1.1
      linarith
  have hRightZero : w 1 = 0 ∨ w 3 = 0 := by
    rcases hRightAlt with h | h | h
    · exfalso
      have : mu 4 < lam externalRight := by simpa [mu] using hrightLobe.1
      have h14 : mu 1 < mu 4 := by
        exact lt_trans (lt_trans h12 (hstrict (by decide))) h34
      have : lam externalRight < mu 1 := by simpa [mu] using h.1.2
      linarith
    · exfalso
      have : mu 4 < lam externalRight := by simpa [mu] using hrightLobe.1
      have : lam externalRight < mu 3 := by simpa [mu] using h.1.2
      linarith
    · exact h.2
  obtain ⟨_rho, _hrho, _sigma, _hsigma, _h0,
      hface1, hface2, hface3, hface4, _h5⟩ :=
    data.exists_ordered_sixNode_cluster_rootPair_endpoint_iff
      hlam hblock hnonzero hcard hw
  rcases hLeftZero with hw2 | hw4
  · rcases hRightZero with hw1 | hw3
    · have hEq := (hface1.mp hw1).symm.trans (hface2.mp hw2)
      exact False.elim (h12.ne hEq)
    · exact ⟨hw2, hw3⟩
  · rcases hRightZero with hw1 | hw3
    · exact False.elim
        (data.sixNode_two_neutral_outer_faces_cluster_impossible
          hlam hblock hnonzero hcard hneutralLeft hneutralRight
          hleftLobe hrightLobe hw hw1 hw4)
    · have hEq := (hface3.mp hw3).symm.trans (hface4.mp hw4)
      exact False.elim (h34.ne hEq)

/-- A simultaneous middle-lobe neutral mode is incompatible with the inner
corner forced by neutral modes in both outer lobes. -/
theorem ThreeStepCompletionData.sixNode_three_lobes_neutral_cluster_impossible
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {externalLeft externalMiddle externalRight : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex data externalLeft)
    (hneutralMiddle : ThreeStepCompletionNeutralIndex data externalMiddle)
    (hneutralRight : ThreeStepCompletionNeutralIndex data externalRight)
    (hleftLobe : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hmiddleLobe : lam externalMiddle ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 2)
      (orderedCompletionSpectrum hlam data hcard 3))
    (hrightLobe : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5))
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    False := by
  have hinner := data.sixNode_two_outer_neutral_cluster_inner_faces
    hlam hblock hnonzero hcard hneutralLeft hneutralRight
      hleftLobe hrightLobe hw
  have hMiddleAlt := sixNode_neutral_cluster_lobe_alternatives
    hlam hblock hnonzero data hcard hneutralMiddle hw
  have hMiddleZero : w 1 = 0 ∨ w 4 = 0 := by
    let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
    have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
    rcases hMiddleAlt with h | h | h
    · exfalso
      have : mu 2 < lam externalMiddle := by simpa [mu] using hmiddleLobe.1
      have : lam externalMiddle < mu 1 := by simpa [mu] using h.1.2
      have h12 : mu 1 < mu 2 := hstrict (by decide)
      linarith
    · exact h.2
    · exfalso
      have : lam externalMiddle < mu 3 := by simpa [mu] using hmiddleLobe.2
      have : mu 4 < lam externalMiddle := by simpa [mu] using h.1.1
      have h34 : mu 3 < mu 4 := hstrict (by decide)
      linarith
  obtain ⟨_rho, _hrho, _sigma, _hsigma, _h0,
      hface1, hface2, hface3, hface4, _h5⟩ :=
    data.exists_ordered_sixNode_cluster_rootPair_endpoint_iff
      hlam hblock hnonzero hcard hw
  rcases hMiddleZero with hw1 | hw4
  · have hEq := (hface1.mp hw1).symm.trans (hface2.mp hinner.1)
    have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
    exact (hstrict (by decide)).ne hEq
  · have hEq := (hface3.mp hinner.2).symm.trans (hface4.mp hw4)
    have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
    exact (hstrict (by decide)).ne hEq

/-- Two inner-face cluster points have the same recovered quadratic and
hence the same complete weight vector. -/
theorem ThreeStepCompletionData.ordered_sixNode_cluster_eq_of_inner_faces
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {w z : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hz : MapClusterPt z atTop
      (orderedCompletionRetraction hlam data hcard))
    (hwInner : w 2 = 0 ∧ w 3 = 0)
    (hzInner : z 2 = 0 ∧ z 3 = 0) :
    w = z := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have h23 : mu 2 < mu 3 :=
    orderedCompletionSpectrum_strictMono hlam data hcard (by decide)
  obtain ⟨kw, hrecw, _rhoW, _hrhoW, _sigmaW, _hsigmaW, _hfacW⟩ :=
    data.ordered_sixNode_cluster_quadratic_recovery
      hlam hblock hnonzero hcard hw
  obtain ⟨kz, hrecz, _rhoZ, _hrhoZ, _sigmaZ, _hsigmaZ, _hfacZ⟩ :=
    data.ordered_sixNode_cluster_quadratic_recovery
      hlam hblock hnonzero hcard hz
  have hkw2 : generalMonicEval 2 kw (mu 2) = 0 := by
    have h := hrecw 2
    change w 2 * threeStepLimitEval data.cEven (mu 2) =
      data.energy * sixNodeNodalWeight mu 2 *
        generalMonicEval 2 kw (mu 2) at h
    rw [hwInner.1, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero data.energy_pos.ne'
        (sixNode_nodalWeight_ne_zero hmu 2))
  have hkw3 : generalMonicEval 2 kw (mu 3) = 0 := by
    have h := hrecw 3
    change w 3 * threeStepLimitEval data.cEven (mu 3) =
      data.energy * sixNodeNodalWeight mu 3 *
        generalMonicEval 2 kw (mu 3) at h
    rw [hwInner.2, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero data.energy_pos.ne'
        (sixNode_nodalWeight_ne_zero hmu 3))
  have hkz2 : generalMonicEval 2 kz (mu 2) = 0 := by
    have h := hrecz 2
    change z 2 * threeStepLimitEval data.cEven (mu 2) =
      data.energy * sixNodeNodalWeight mu 2 *
        generalMonicEval 2 kz (mu 2) at h
    rw [hzInner.1, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero data.energy_pos.ne'
        (sixNode_nodalWeight_ne_zero hmu 2))
  have hkz3 : generalMonicEval 2 kz (mu 3) = 0 := by
    have h := hrecz 3
    change z 3 * threeStepLimitEval data.cEven (mu 3) =
      data.energy * sixNodeNodalWeight mu 3 *
        generalMonicEval 2 kz (mu 3) at h
    rw [hzInner.2, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero data.energy_pos.ne'
        (sixNode_nodalWeight_ne_zero hmu 3))
  have hpolyW : sixNodeRecoveredQuadratic kw =
      (Polynomial.X - Polynomial.C (mu 2)) *
        (Polynomial.X - Polynomial.C (mu 3)) := by
    apply monicQuadratic_eq_of_returnedRootPair
      (sixNodeRecoveredQuadratic_isMonicOfDegree kw)
    refine ⟨?_, ?_, h23.ne⟩
    · change (sixNodeRecoveredQuadratic kw).eval (mu 2) = 0
      simpa using hkw2
    · change (sixNodeRecoveredQuadratic kw).eval (mu 3) = 0
      simpa using hkw3
  have hpolyZ : sixNodeRecoveredQuadratic kz =
      (Polynomial.X - Polynomial.C (mu 2)) *
        (Polynomial.X - Polynomial.C (mu 3)) := by
    apply monicQuadratic_eq_of_returnedRootPair
      (sixNodeRecoveredQuadratic_isMonicOfDegree kz)
    refine ⟨?_, ?_, h23.ne⟩
    · change (sixNodeRecoveredQuadratic kz).eval (mu 2) = 0
      simpa using hkz2
    · change (sixNodeRecoveredQuadratic kz).eval (mu 3) = 0
      simpa using hkz3
  have hkEval (i : Fin 6) :
      generalMonicEval 2 kw (mu i) = generalMonicEval 2 kz (mu i) := by
    have h := congrArg (fun P : Polynomial ℝ ↦ P.eval (mu i))
      (hpolyW.trans hpolyZ.symm)
    simpa using h
  funext i
  apply mul_right_cancel₀ (data.ordered_even_eval_ne_zero hlam hcard i)
  have hi := hrecw i
  change w i * threeStepLimitEval data.cEven (mu i) =
    data.energy * sixNodeNodalWeight mu i *
      generalMonicEval 2 kw (mu i) at hi
  rw [hkEval i] at hi
  have hiZ := hrecz i
  change z i * threeStepLimitEval data.cEven (mu i) =
    data.energy * sixNodeNodalWeight mu i *
      generalMonicEval 2 kz (mu i) at hiZ
  exact hi.trans hiZ.symm

/-- Singleton omega-set property for a six-node ordered completion
retraction. -/
def SixNodeCompletionOmegaSubsingleton
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) : Prop :=
  ∀ {w z : Fin 6 → ℝ},
    MapClusterPt w atTop (orderedCompletionRetraction hlam data hcard) →
    MapClusterPt z atTop (orderedCompletionRetraction hlam data hcard) →
    w = z

/-- A neutral mode in each outer lobe makes the six-node omega set a
singleton at the inner corner. -/
theorem ThreeStepCompletionData.sixNodeCompletionOmegaSubsingleton_of_two_outer_neutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {externalLeft externalRight : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex data externalLeft)
    (hneutralRight : ThreeStepCompletionNeutralIndex data externalRight)
    (hleftLobe : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hrightLobe : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5)) :
    SixNodeCompletionOmegaSubsingleton hlam data hcard := by
  intro w z hw hz
  apply data.ordered_sixNode_cluster_eq_of_inner_faces
    hlam hblock hnonzero hcard hw hz
  · exact data.sixNode_two_outer_neutral_cluster_inner_faces
      hlam hblock hnonzero hcard hneutralLeft hneutralRight
        hleftLobe hrightLobe hw
  · exact data.sixNode_two_outer_neutral_cluster_inner_faces
      hlam hblock hnonzero hcard hneutralLeft hneutralRight
        hleftLobe hrightLobe hz

/-- Orbit convergence in the two-outer-lobe six-node case. -/
theorem threeStepOrbit_even_odd_tendsto_of_completion_card_six_of_two_outer_neutral
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {externalLeft externalRight : ι}
    (hneutralLeft : ThreeStepCompletionNeutralIndex data externalLeft)
    (hneutralRight : ThreeStepCompletionNeutralIndex data externalRight)
    (hleftLobe : lam externalLeft ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 0)
      (orderedCompletionSpectrum hlam data hcard 1))
    (hrightLobe : lam externalRight ∈ Ioo
      (orderedCompletionSpectrum hlam data hcard 4)
      (orderedCompletionSpectrum hlam data hcard 5)) :
    ∃ u v : ι → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  have hsimplex : ∀ n,
      orderedCompletionRetraction hlam data hcard n ∈
        stdSimplex ℝ (Fin 6) := by
    intro n
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) n
  have homega : SixNodeCompletionOmegaSubsingleton hlam data hcard :=
    data.sixNodeCompletionOmegaSubsingleton_of_two_outer_neutral
      hlam hblock hnonzero hcard hneutralLeft hneutralRight
        hleftLobe hrightLobe
  obtain ⟨wStar, _hwStar, hwTendsto⟩ :=
    tendsto_of_compact_range_of_subsingleton_mapClusterPts
      (isCompact_stdSimplex ℝ (Fin 6)) hsimplex homega
  exact threeStepOrbit_even_odd_tendsto_of_orderedCompletionRetraction_tendsto
    hlam hblock data hcard hwTendsto

end

end ProofProject
