module

public import ProofProject.Perturbation

@[expose] public section


/-!
# Robust one-crossing and finite variation

This file separates the real-sequence endpoint of the six-node argument from
the analytic work which produces its recurrences.

An `ℓ¹` additive error and a square-summable normal are *not* by themselves
enough for convergence of a near-identity centre.  Small alternating plateaux
can have summable transition errors and square budget while driving a bounded
parameter through nonconvergent sawteeth.  The extra hypothesis below is the
minimal one-sided selector actually used by a one-crossing proof: once the
normal is nonnegative, the complete perturbed recurrence must keep it
nonnegative.  It is stated as an explicit inequality on the additive error,
not hidden in an abstract predicate.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A one-sided error barrier for a scalar affine recurrence implies that its
normal is eventually nonnegative or eventually nonpositive.

The barrier is exactly what prevents the additive error from pushing a
nonnegative normal back through zero.  No size or summability assumption on
`xi` can replace this one-sided condition. -/
theorem eventually_oneSided_of_oneSided_additive_recurrence
    {z multiplier forcing xi : ℕ → ℝ} {N : ℕ}
    (hrec : ∀ n,
      z (n + 1) = multiplier n * z n + forcing n + xi n)
    (hbarrier : ∀ n, N ≤ n → 0 ≤ z n →
      -(multiplier n * z n + forcing n) ≤ xi n) :
    (∀ᶠ n in atTop, 0 ≤ z n) ∨ (∀ᶠ n in atTop, z n ≤ 0) := by
  by_cases hcross : ∃ n, N ≤ n ∧ 0 ≤ z n
  · obtain ⟨n, hnN, hzn⟩ := hcross
    left
    refine eventually_atTop.mpr ⟨n, fun k hnk ↦ ?_⟩
    induction k, hnk using Nat.le_induction with
    | base => exact hzn
    | succ k hnk ih =>
        rw [hrec k]
        have hb := hbarrier k (hnN.trans hnk) ih
        linarith
  · right
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hnot : ¬ 0 ≤ z n := by
      intro hz
      exact hcross ⟨n, hn, hz⟩
    exact le_of_lt (lt_of_not_ge hnot)

private theorem summable_main_of_nonnegative_of_tendsto
    {alpha main error : ℕ → ℝ} {a : ℝ}
    (hmain : ∀ n, 0 ≤ main n)
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      alpha (n + 1) - alpha n = main n + error n)
    (halpha : Tendsto alpha atTop (nhds a)) :
    Summable main := by
  have herror' : Summable error := herror.of_abs
  have hpartial (n : ℕ) :
      (∑ i ∈ Finset.range n, main i) =
        alpha n - alpha 0 - ∑ i ∈ Finset.range n, error i := by
    calc
      (∑ i ∈ Finset.range n, main i) =
          ∑ i ∈ Finset.range n,
            ((alpha (i + 1) - alpha i) - error i) := by
        apply Finset.sum_congr rfl
        intro i _
        linarith [hstep i]
      _ = (∑ i ∈ Finset.range n, (alpha (i + 1) - alpha i)) -
          ∑ i ∈ Finset.range n, error i := by
        rw [Finset.sum_sub_distrib]
      _ = alpha n - alpha 0 - ∑ i ∈ Finset.range n, error i := by
        rw [Finset.sum_range_sub]
  have herrorPartial : Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n, error i) atTop
      (nhds (∑' n, error n)) := herror'.hasSum.tendsto_sum_nat
  have hpartialTendsto : Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n, main i) atTop
      (nhds (a - alpha 0 - ∑' n, error n)) := by
    convert (halpha.sub tendsto_const_nhds).sub herrorPartial using 1
    ext n
    exact hpartial n
  exact ((hasSum_iff_tendsto_nat_of_nonneg hmain _).2 hpartialTendsto).summable

private theorem summable_abs_increment_of_bounded_oriented_all
    {alpha main error : ℕ → ℝ}
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      alpha (n + 1) - alpha n = main n + error n)
    (horiented : (∀ n, 0 ≤ main n) ∨ (∀ n, main n ≤ 0)) :
    Summable (fun n ↦ |alpha (n + 1) - alpha n|) := by
  have herror' : Summable error := herror.of_abs
  have horientedEventually :
      (∀ᶠ n in atTop, 0 ≤ main n) ∨
        (∀ᶠ n in atTop, main n ≤ 0) := by
    rcases horiented with hpos | hneg
    · exact Or.inl (Eventually.of_forall hpos)
    · exact Or.inr (Eventually.of_forall hneg)
  obtain ⟨a, halpha⟩ :=
    bounded_tendsto_of_summable_error_and_eventually_oriented
      hbelow habove herror' hstep horientedEventually
  have hmainAbs : Summable (fun n ↦ |main n|) := by
    rcases horiented with hpos | hneg
    · have hmain := summable_main_of_nonnegative_of_tendsto
        hpos herror hstep halpha
      exact hmain.congr fun n ↦ (abs_of_nonneg (hpos n)).symm
    · have hnegMain : Summable (fun n ↦ -main n) := by
        apply summable_main_of_nonnegative_of_tendsto
          (alpha := fun n ↦ -alpha n) (error := fun n ↦ -error n)
          (a := -a)
        · intro n
          linarith [hneg n]
        · simpa using herror
        · intro n
          have hs := hstep n
          linarith [hs]
        · exact halpha.neg
      exact hnegMain.congr fun n ↦ (abs_of_nonpos (hneg n)).symm
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
    (hmainAbs.add herror)
  rw [hstep n]
  exact abs_add_le _ _

/-- A bounded scalar with a summably perturbed, eventually oriented increment
has finite total variation, not merely a limit. -/
theorem summable_abs_increment_of_bounded_summable_error_eventually_oriented
    {alpha main error : ℕ → ℝ}
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (herror : Summable (fun n ↦ |error n|))
    (hstep : ∀ n,
      alpha (n + 1) - alpha n = main n + error n)
    (horiented : (∀ᶠ n in atTop, 0 ≤ main n) ∨
      (∀ᶠ n in atTop, main n ≤ 0)) :
    Summable (fun n ↦ |alpha (n + 1) - alpha n|) := by
  rcases horiented with hpos | hneg
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
    let alphaTail : ℕ → ℝ := fun n ↦ alpha (N + n)
    let mainTail : ℕ → ℝ := fun n ↦ main (N + n)
    let errorTail : ℕ → ℝ := fun n ↦ error (N + n)
    have hbelowTail : BddBelow (Set.range alphaTail) := by
      obtain ⟨lo, hlo⟩ := hbelow
      exact ⟨lo, fun x hx ↦ by
        obtain ⟨n, rfl⟩ := hx
        exact hlo ⟨N + n, rfl⟩⟩
    have haboveTail : BddAbove (Set.range alphaTail) := by
      obtain ⟨hi, hhi⟩ := habove
      exact ⟨hi, fun x hx ↦ by
        obtain ⟨n, rfl⟩ := hx
        exact hhi ⟨N + n, rfl⟩⟩
    have herrorTail : Summable (fun n ↦ |errorTail n|) := by
      exact herror.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
    have hstepTail (n : ℕ) :
        alphaTail (n + 1) - alphaTail n = mainTail n + errorTail n := by
      dsimp [alphaTail, mainTail, errorTail]
      rw [show N + (n + 1) = (N + n) + 1 by omega]
      exact hstep (N + n)
    have hmainTail (n : ℕ) : 0 ≤ mainTail n :=
      hN (N + n) (Nat.le_add_right N n)
    have htail := summable_abs_increment_of_bounded_oriented_all
      hbelowTail haboveTail herrorTail hstepTail (Or.inl hmainTail)
    apply (summable_nat_add_iff N).1
    simpa [alphaTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hneg
    let alphaTail : ℕ → ℝ := fun n ↦ alpha (N + n)
    let mainTail : ℕ → ℝ := fun n ↦ main (N + n)
    let errorTail : ℕ → ℝ := fun n ↦ error (N + n)
    have hbelowTail : BddBelow (Set.range alphaTail) := by
      obtain ⟨lo, hlo⟩ := hbelow
      exact ⟨lo, fun x hx ↦ by
        obtain ⟨n, rfl⟩ := hx
        exact hlo ⟨N + n, rfl⟩⟩
    have haboveTail : BddAbove (Set.range alphaTail) := by
      obtain ⟨hi, hhi⟩ := habove
      exact ⟨hi, fun x hx ↦ by
        obtain ⟨n, rfl⟩ := hx
        exact hhi ⟨N + n, rfl⟩⟩
    have herrorTail : Summable (fun n ↦ |errorTail n|) := by
      exact herror.comp_injective (fun _ _ h ↦ Nat.add_left_cancel h)
    have hstepTail (n : ℕ) :
        alphaTail (n + 1) - alphaTail n = mainTail n + errorTail n := by
      dsimp [alphaTail, mainTail, errorTail]
      rw [show N + (n + 1) = (N + n) + 1 by omega]
      exact hstep (N + n)
    have hmainTail (n : ℕ) : mainTail n ≤ 0 :=
      hN (N + n) (Nat.le_add_right N n)
    have htail := summable_abs_increment_of_bounded_oriented_all
      hbelowTail haboveTail herrorTail hstepTail (Or.inr hmainTail)
    apply (summable_nat_add_iff N).1
    simpa [alphaTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

/-- A scalar one-crossing recurrence drives a bounded parameter through only
finite total variation when its cross term and additive parameter error are
dominated by one summable nonnegative budget.

The one-sided barrier is indispensable.  Summability of `xi` alone would not
imply the conclusion. -/
theorem robust_oneCrossing_finiteVariation
    {alpha z multiplier forcing xi coefficient cross error budget : ℕ → ℝ}
    {N : ℕ} {C : ℝ}
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (hrec : ∀ n,
      z (n + 1) = multiplier n * z n + forcing n + xi n)
    (hbarrier : ∀ n, N ≤ n → 0 ≤ z n →
      -(multiplier n * z n + forcing n) ≤ xi n)
    (hbudget : Summable budget)
    (hcross : ∀ n, |cross n| ≤ C * budget n)
    (herror : ∀ n, |error n| ≤ C * budget n)
    (hstep : ∀ n,
      alpha (n + 1) - alpha n =
        coefficient n * z n + cross n + error n)
    (hcoefficient : (∀ n, N ≤ n → 0 ≤ coefficient n) ∨
      (∀ n, N ≤ n → coefficient n ≤ 0)) :
    Summable (fun n ↦ |alpha (n + 1) - alpha n|) ∧
      ∃ a : ℝ, Tendsto alpha atTop (nhds a) := by
  have hscaled : Summable (fun n ↦ C * budget n) := hbudget.mul_left C
  have hcrossAbs : Summable (fun n ↦ |cross n|) :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) hcross hscaled
  have herrorAbs : Summable (fun n ↦ |error n|) :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) herror hscaled
  have htotalError : Summable (fun n ↦ |cross n + error n|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (hcrossAbs.add herrorAbs)
    exact abs_add_le _ _
  have hzsign := eventually_oneSided_of_oneSided_additive_recurrence
    hrec hbarrier
  have hmainSign :
      (∀ᶠ n in atTop, 0 ≤ coefficient n * z n) ∨
        (∀ᶠ n in atTop, coefficient n * z n ≤ 0) := by
    have hlate : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop N
    rcases hcoefficient with hcoeffPos | hcoeffNeg <;>
      rcases hzsign with hzPos | hzNeg
    · left
      filter_upwards [hlate, hzPos] with n hnN hn
      exact mul_nonneg (hcoeffPos n hnN) hn
    · right
      filter_upwards [hlate, hzNeg] with n hnN hn
      exact mul_nonpos_of_nonneg_of_nonpos (hcoeffPos n hnN) hn
    · right
      filter_upwards [hlate, hzPos] with n hnN hn
      exact mul_nonpos_of_nonpos_of_nonneg (hcoeffNeg n hnN) hn
    · left
      filter_upwards [hlate, hzNeg] with n hnN hn
      exact mul_nonneg_of_nonpos_of_nonpos (hcoeffNeg n hnN) hn
  have hvariation :=
    summable_abs_increment_of_bounded_summable_error_eventually_oriented
      hbelow habove htotalError
      (fun n ↦ by simpa [add_assoc] using hstep n) hmainSign
  refine ⟨hvariation, ?_⟩
  have hdist : Summable (fun n ↦ dist (alpha n) (alpha (n + 1))) := by
    simpa [Real.dist_eq, abs_sub_comm] using hvariation
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)

/-- Paired form tailored to the two separated six-node second-kind roots.
The two weighted square series are the chord-coercivity budget; `external` is
the common summable additive-error budget.

The hypotheses `hbarrierRho` and `hbarrierSigma` are the restart-specific
selector conditions which must still be established from exact forcing signs
or a stronger retraction.  Neither follows from summability alone. -/
theorem robust_twoRoot_finiteVariation
    {rho sigma zRho zSigma multiplierRho multiplierSigma
      forcingRho forcingSigma xiRho xiSigma coefficientRho coefficientSigma
      crossRho crossSigma errorRho errorSigma
      dRho dSigma external : ℕ → ℝ}
    {N : ℕ} {C : ℝ}
    (hC : 0 ≤ C)
    (hrhoBelow : BddBelow (Set.range rho))
    (hrhoAbove : BddAbove (Set.range rho))
    (hsigmaBelow : BddBelow (Set.range sigma))
    (hsigmaAbove : BddAbove (Set.range sigma))
    (hrecRho : ∀ n, zRho (n + 1) =
      multiplierRho n * zRho n + forcingRho n + xiRho n)
    (hrecSigma : ∀ n, zSigma (n + 1) =
      multiplierSigma n * zSigma n + forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho n →
      -(multiplierRho n * zRho n + forcingRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma n →
      -(multiplierSigma n * zSigma n + forcingSigma n) ≤ xiSigma n)
    (hdRho : ∀ n, 0 ≤ dRho n)
    (hdSigma : ∀ n, 0 ≤ dSigma n)
    (hexternal : ∀ n, 0 ≤ external n)
    (hweightedRho : Summable (fun n ↦ dRho n * zRho n ^ 2))
    (hweightedSigma : Summable (fun n ↦ dSigma n * zSigma n ^ 2))
    (hexternalSummable : Summable external)
    (hcrossRho : ∀ n,
      |crossRho n| ≤ C * (dSigma n * zSigma n ^ 2))
    (hcrossSigma : ∀ n,
      |crossSigma n| ≤ C * (dRho n * zRho n ^ 2))
    (herrorRho : ∀ n, |errorRho n| ≤ C * external n)
    (herrorSigma : ∀ n, |errorSigma n| ≤ C * external n)
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      coefficientRho n * zRho n + crossRho n + errorRho n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      coefficientSigma n * zSigma n + crossSigma n + errorSigma n)
    (hcoefficientRho : ∀ n, N ≤ n → coefficientRho n ≤ 0)
    (hcoefficientSigma : ∀ n, N ≤ n → 0 ≤ coefficientSigma n) :
    Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      (∃ rhoStar : ℝ, Tendsto rho atTop (nhds rhoStar)) ∧
      ∃ sigmaStar : ℝ, Tendsto sigma atTop (nhds sigmaStar) := by
  let budgetRho : ℕ → ℝ := fun n ↦
    dSigma n * zSigma n ^ 2 + external n
  let budgetSigma : ℕ → ℝ := fun n ↦
    dRho n * zRho n ^ 2 + external n
  have hbudgetRho : Summable budgetRho := by
    exact hweightedSigma.add hexternalSummable
  have hbudgetSigma : Summable budgetSigma := by
    exact hweightedRho.add hexternalSummable
  have hcrossRho' (n : ℕ) : |crossRho n| ≤ C * budgetRho n := by
    have hext := hexternal n
    have hmul :
        C * (dSigma n * zSigma n ^ 2) ≤ C * budgetRho n := by
      apply mul_le_mul_of_nonneg_left _ hC
      dsimp [budgetRho]
      linarith
    exact (hcrossRho n).trans hmul
  have hcrossSigma' (n : ℕ) : |crossSigma n| ≤ C * budgetSigma n := by
    have hext := hexternal n
    have hmul :
        C * (dRho n * zRho n ^ 2) ≤ C * budgetSigma n := by
      apply mul_le_mul_of_nonneg_left _ hC
      dsimp [budgetSigma]
      linarith
    exact (hcrossSigma n).trans hmul
  have herrorRho' (n : ℕ) : |errorRho n| ≤ C * budgetRho n := by
    have hw : 0 ≤ dSigma n * zSigma n ^ 2 :=
      mul_nonneg (hdSigma n) (sq_nonneg _)
    have hmul : C * external n ≤ C * budgetRho n := by
      apply mul_le_mul_of_nonneg_left _ hC
      dsimp [budgetRho]
      linarith
    exact (herrorRho n).trans hmul
  have herrorSigma' (n : ℕ) : |errorSigma n| ≤ C * budgetSigma n := by
    have hw : 0 ≤ dRho n * zRho n ^ 2 :=
      mul_nonneg (hdRho n) (sq_nonneg _)
    have hmul : C * external n ≤ C * budgetSigma n := by
      apply mul_le_mul_of_nonneg_left _ hC
      dsimp [budgetSigma]
      linarith
    exact (herrorSigma n).trans hmul
  obtain ⟨hrhoVariation, rhoStar, hrhoTendsto⟩ :=
    robust_oneCrossing_finiteVariation hrhoBelow hrhoAbove
      hrecRho hbarrierRho hbudgetRho
      hcrossRho' herrorRho' hstepRho (Or.inr hcoefficientRho)
  obtain ⟨hsigmaVariation, sigmaStar, hsigmaTendsto⟩ :=
    robust_oneCrossing_finiteVariation hsigmaBelow hsigmaAbove
      hrecSigma hbarrierSigma hbudgetSigma
      hcrossSigma' herrorSigma' hstepSigma (Or.inl hcoefficientSigma)
  exact ⟨hrhoVariation, hsigmaVariation,
    ⟨rhoStar, hrhoTendsto⟩, sigmaStar, hsigmaTendsto⟩

end

end ProofProject
