module

public import ProofProject.SixNodeCompletionAdaptedQuotientSelectedDynamicLocal

@[expose] public section


/-!
# A dominating dynamic source for the exceptional selected coefficient

Once a bounded source has been found, its coefficient may be
replaced by a sufficiently large nonnegative multiple of the positive
dynamic coefficient. The replacement only decreases the signed
intrinsic source, while its additional absolute value is controlled by the
existing `v*q^2` term in the tail energy. The selected adapted coefficient
then becomes constant, so the increment is identically zero.

This separates the geometric existence problem from the
otherwise artificial requirement that the same representative have a
controlled discrete derivative.
-/

namespace ProofProject

noncomputable section

open Filter

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

namespace SixNodeUpperExceptionalFaceCoefficientIntrinsicData

/-- Replace an upper source by a dominating multiple of the dynamic
normalization. The resulting selected `kappa` is constant. -/
theorem exists_dominatingDynamicSource_with_selectedKappa
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) :
    ∃ source' : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source') := by
  let ell : ℕ → ℝ :=
    sixNodeUpperExceptionalDynamicEnergySlope
      hlam completion hcard factorData
  obtain ⟨ell0, hell0, hellLower⟩ :=
    factorData.exists_eventually_upperExceptionalDynamicEnergySlope_lowerBound
      hlam hblock completion hcard hsigma
  obtain ⟨B, hB, hsourceBound⟩ := source.f₂_bounded
  have hellTendsto : Tendsto ell atTop
      (nhds (sixNodeUpperExceptionalEnergySlope
        (orderedCompletionSpectrum hlam completion hcard)
        completion.energy
        (orderedCompletionSpectrum hlam completion hcard 4))) := by
    exact factorData.tendsto_upperExceptionalDynamicEnergySlope
      hlam hblock completion hcard hsigma
  obtain ⟨E, hE, hellBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellTendsto
  let L : ℝ := B / ell0
  let f₂' : ℕ → ℝ := fun n ↦ L * ell n
  have hL : 0 ≤ L := div_nonneg hB hell0.le
  have hf₂'Bound : ∀ᶠ n in atTop, |f₂' n| ≤ L * E := by
    filter_upwards [hellBound] with n hn
    dsimp only [f₂']
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left hn hL
  have hnewBound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, |f₂' n| ≤ C :=
    ⟨L * E, mul_nonneg hL hE, hf₂'Bound⟩
  have hdominates : ∀ᶠ n in atTop, source.f₂ n ≤ f₂' n := by
    filter_upwards [hsourceBound, hellLower] with n hfn helln
    have hBeq : B = L * ell0 := by
      dsimp only [L]
      field_simp [hell0.ne']
    have hBell : B ≤ L * ell n := by
      rw [hBeq]
      exact mul_le_mul_of_nonneg_left helln hL
    exact (le_abs_self (source.f₂ n)).trans (hfn.trans hBell)
  have hintrinsic_le : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂' n ≤
        sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData source.f₂ n := by
    filter_upwards [hdominates] with n hn
    unfold sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
    have hv : 0 ≤ sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n := by
      unfold sixNodeUpperExceptionalOmittedMass
        orderedCompletionRetraction
      apply faceRetraction_nonneg
      · exact fun i ↦ sq_nonneg _
      · unfold faceMass
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hq : 0 ≤ factorData.upperExceptionalPhysicalQ n ^ 2 :=
      sq_nonneg _
    have hdiff : source.f₂ n - f₂' n ≤ 0 := sub_nonpos.mpr hn
    have hproduct :
        sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.upperExceptionalPhysicalQ n ^ 2 *
            (source.f₂ n - f₂' n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv hq) hdiff
    linarith
  have hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂' n ≤
        -source.cIntrinsic *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          source.sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|) := by
    filter_upwards [hintrinsic_le, source.intrinsic] with n hle hold
    exact hle.trans hold
  let extra : ℝ := B + L * E
  have hextra : 0 ≤ extra := by
    dsimp only [extra]
    positivity
  have hintrinsicAbs : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂' n| ≤
        (source.intrinsicAbsCoeff + extra) *
          sixNodeUpperExceptionalTailEnergy
            hlam completion hcard N factorData n := by
    filter_upwards [source.intrinsic_abs, hsourceBound, hf₂'Bound] with
        n hold hfold hfnew
    let v := sixNodeUpperExceptionalOmittedMass
      hlam completion hcard N n
    let q := factorData.upperExceptionalPhysicalQ n
    let tail := sixNodeUpperExceptionalTailEnergy
      hlam completion hcard N factorData n
    have hv : 0 ≤ v := by
      dsimp only [v, sixNodeUpperExceptionalOmittedMass,
        orderedCompletionRetraction]
      apply faceRetraction_nonneg
      · exact fun i ↦ sq_nonneg _
      · unfold faceMass
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hq : 0 ≤ q ^ 2 := sq_nonneg _
    have houtside : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hd : 0 ≤ sixNodeUpperExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) rho n :=
      factorData.upperExceptionalPivotDissipation_nonnegative n
    have htail : 0 ≤ tail := by
      dsimp only [tail, sixNodeUpperExceptionalTailEnergy]
      positivity
    have hvqTail : v * q ^ 2 ≤ tail := by
      dsimp only [tail, v, q, sixNodeUpperExceptionalTailEnergy]
      nlinarith [mul_nonneg hd
        (sq_nonneg (factorData.upperExceptionalPhysicalA n)),
        mul_nonneg hv hq, houtside]
    have hdiff : |source.f₂ n - f₂' n| ≤ extra := by
      calc
        |source.f₂ n - f₂' n| ≤
            |source.f₂ n| + |f₂' n| := abs_sub _ _
        _ ≤ B + L * E := add_le_add hfold hfnew
        _ = extra := rfl
    have hexact :
        sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
            hlam completion hcard N factorData f₂' n =
          sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
              hlam completion hcard N factorData source.f₂ n +
            v * q ^ 2 * (source.f₂ n - f₂' n) := by
      dsimp only [v, q]
      unfold sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
      ring
    rw [hexact]
    calc
      |sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
            hlam completion hcard N factorData source.f₂ n +
          v * q ^ 2 * (source.f₂ n - f₂' n)| ≤
          |sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
              hlam completion hcard N factorData source.f₂ n| +
            |v * q ^ 2 * (source.f₂ n - f₂' n)| := abs_add_le _ _
      _ ≤ source.intrinsicAbsCoeff * tail +
            (v * q ^ 2) * extra := by
          apply add_le_add hold
          rw [abs_mul, abs_of_nonneg (mul_nonneg hv hq)]
          exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg hv hq)
      _ ≤ source.intrinsicAbsCoeff * tail + tail * extra := by
          gcongr
      _ = (source.intrinsicAbsCoeff + extra) * tail := by ring
  let source' : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData :=
    { f₂ := f₂'
      f₂_bounded := hnewBound
      cIntrinsic := source.cIntrinsic
      sourceCoeff := source.sourceCoeff
      intrinsicAbsCoeff := source.intrinsicAbsCoeff + extra
      cIntrinsic_pos := source.cIntrinsic_pos
      sourceCoeff_nonnegative := source.sourceCoeff_nonnegative
      intrinsicAbsCoeff_nonnegative :=
        add_nonneg source.intrinsicAbsCoeff_nonnegative hextra
      intrinsic := hintrinsic
      intrinsic_abs := hintrinsicAbs }
  refine ⟨source', ⟨{
    kappaIncrementCoeff := 0
    kappaIncrementCoeff_nonnegative := le_rfl
    kappa_increment := ?_ }⟩⟩
  apply Filter.Eventually.of_forall
  intro n
  have hn := factorData.upperExceptionalDynamicEnergySlope_pos
    hlam completion hcard n
  have hn1 := factorData.upperExceptionalDynamicEnergySlope_pos
    hlam completion hcard (n + 1)
  change 0 < ell n at hn
  change 0 < ell (n + 1) at hn1
  change
    |sixNodeExceptionalAdaptedQuotientKappa f₂' ell (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂' ell n| ≤ 0 * _
  unfold sixNodeExceptionalAdaptedQuotientKappa
  dsimp only [f₂']
  rw [show -(L * ell (n + 1)) / ell (n + 1) = -L by
        rw [neg_div, mul_div_cancel_right₀ L hn1.ne'],
      show -(L * ell n) / ell n = -L by
        rw [neg_div, mul_div_cancel_right₀ L hn.ne']]
  simp

end SixNodeUpperExceptionalFaceCoefficientIntrinsicData

namespace SixNodeLowerExceptionalFaceCoefficientIntrinsicData

/-- Reflected dominating-source construction. -/
theorem exists_dominatingDynamicSource_with_selectedKappa
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) :
    ∃ source' : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
          source') := by
  let ell : ℕ → ℝ :=
    sixNodeLowerExceptionalDynamicEnergySlope
      hlam completion hcard factorData
  obtain ⟨ell0, hell0, hellLower⟩ :=
    factorData.exists_eventually_lowerExceptionalDynamicEnergySlope_lowerBound
      hlam hblock completion hcard hrho
  obtain ⟨B, hB, hsourceBound⟩ := source.f₂_bounded
  have hellTendsto : Tendsto ell atTop
      (nhds (sixNodeLowerExceptionalEnergySlope
        (orderedCompletionSpectrum hlam completion hcard)
        completion.energy
        (orderedCompletionSpectrum hlam completion hcard 1))) := by
    exact factorData.tendsto_lowerExceptionalDynamicEnergySlope
      hlam hblock completion hcard hrho
  obtain ⟨E, hE, hellBound⟩ :=
    exists_nonnegative_eventual_abs_bound_of_tendsto hellTendsto
  let L : ℝ := B / ell0
  let f₂' : ℕ → ℝ := fun n ↦ L * ell n
  have hL : 0 ≤ L := div_nonneg hB hell0.le
  have hf₂'Bound : ∀ᶠ n in atTop, |f₂' n| ≤ L * E := by
    filter_upwards [hellBound] with n hn
    dsimp only [f₂']
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left hn hL
  have hnewBound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, |f₂' n| ≤ C :=
    ⟨L * E, mul_nonneg hL hE, hf₂'Bound⟩
  have hdominates : ∀ᶠ n in atTop, source.f₂ n ≤ f₂' n := by
    filter_upwards [hsourceBound, hellLower] with n hfn helln
    have hBeq : B = L * ell0 := by
      dsimp only [L]
      field_simp [hell0.ne']
    have hBell : B ≤ L * ell n := by
      rw [hBeq]
      exact mul_le_mul_of_nonneg_left helln hL
    exact (le_abs_self (source.f₂ n)).trans (hfn.trans hBell)
  have hintrinsic_le : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂' n ≤
        sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData source.f₂ n := by
    filter_upwards [hdominates] with n hn
    unfold sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
    have hv : 0 ≤ sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n := by
      unfold sixNodeLowerExceptionalOmittedMass
        orderedCompletionRetraction
      apply faceRetraction_nonneg
      · exact fun i ↦ sq_nonneg _
      · unfold faceMass
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hq : 0 ≤ factorData.lowerExceptionalPhysicalQ n ^ 2 :=
      sq_nonneg _
    have hdiff : source.f₂ n - f₂' n ≤ 0 := sub_nonpos.mpr hn
    have hproduct :
        sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.lowerExceptionalPhysicalQ n ^ 2 *
            (source.f₂ n - f₂' n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv hq) hdiff
    linarith
  have hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂' n ≤
        -source.cIntrinsic *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          source.sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|) := by
    filter_upwards [hintrinsic_le, source.intrinsic] with n hle hold
    exact hle.trans hold
  let extra : ℝ := B + L * E
  have hextra : 0 ≤ extra := by
    dsimp only [extra]
    positivity
  have hintrinsicAbs : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂' n| ≤
        (source.intrinsicAbsCoeff + extra) *
          sixNodeLowerExceptionalTailEnergy
            hlam completion hcard N factorData n := by
    filter_upwards [source.intrinsic_abs, hsourceBound, hf₂'Bound] with
        n hold hfold hfnew
    let v := sixNodeLowerExceptionalOmittedMass
      hlam completion hcard N n
    let q := factorData.lowerExceptionalPhysicalQ n
    let tail := sixNodeLowerExceptionalTailEnergy
      hlam completion hcard N factorData n
    have hv : 0 ≤ v := by
      dsimp only [v, sixNodeLowerExceptionalOmittedMass,
        orderedCompletionRetraction]
      apply faceRetraction_nonneg
      · exact fun i ↦ sq_nonneg _
      · unfold faceMass
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hq : 0 ≤ q ^ 2 := sq_nonneg _
    have houtside : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hd : 0 ≤ sixNodeLowerExceptionalPivotDissipation
        (orderedCompletionSpectrum hlam completion hcard) sigma n :=
      factorData.lowerExceptionalPivotDissipation_nonnegative n
    have htail : 0 ≤ tail := by
      dsimp only [tail, sixNodeLowerExceptionalTailEnergy]
      positivity
    have hvqTail : v * q ^ 2 ≤ tail := by
      dsimp only [tail, v, q, sixNodeLowerExceptionalTailEnergy]
      nlinarith [mul_nonneg hd
        (sq_nonneg (factorData.lowerExceptionalPhysicalA n)),
        mul_nonneg hv hq, houtside]
    have hdiff : |source.f₂ n - f₂' n| ≤ extra := by
      calc
        |source.f₂ n - f₂' n| ≤
            |source.f₂ n| + |f₂' n| := abs_sub _ _
        _ ≤ B + L * E := add_le_add hfold hfnew
        _ = extra := rfl
    have hexact :
        sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
            hlam completion hcard N factorData f₂' n =
          sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
              hlam completion hcard N factorData source.f₂ n +
            v * q ^ 2 * (source.f₂ n - f₂' n) := by
      dsimp only [v, q]
      unfold sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
      ring
    rw [hexact]
    calc
      |sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
            hlam completion hcard N factorData source.f₂ n +
          v * q ^ 2 * (source.f₂ n - f₂' n)| ≤
          |sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
              hlam completion hcard N factorData source.f₂ n| +
            |v * q ^ 2 * (source.f₂ n - f₂' n)| := abs_add_le _ _
      _ ≤ source.intrinsicAbsCoeff * tail +
            (v * q ^ 2) * extra := by
          apply add_le_add hold
          rw [abs_mul, abs_of_nonneg (mul_nonneg hv hq)]
          exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg hv hq)
      _ ≤ source.intrinsicAbsCoeff * tail + tail * extra := by
          gcongr
      _ = (source.intrinsicAbsCoeff + extra) * tail := by ring
  let source' : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData :=
    { f₂ := f₂'
      f₂_bounded := hnewBound
      cIntrinsic := source.cIntrinsic
      sourceCoeff := source.sourceCoeff
      intrinsicAbsCoeff := source.intrinsicAbsCoeff + extra
      cIntrinsic_pos := source.cIntrinsic_pos
      sourceCoeff_nonnegative := source.sourceCoeff_nonnegative
      intrinsicAbsCoeff_nonnegative :=
        add_nonneg source.intrinsicAbsCoeff_nonnegative hextra
      intrinsic := hintrinsic
      intrinsic_abs := hintrinsicAbs }
  refine ⟨source', ⟨{
    kappaIncrementCoeff := 0
    kappaIncrementCoeff_nonnegative := le_rfl
    kappa_increment := ?_ }⟩⟩
  apply Filter.Eventually.of_forall
  intro n
  have hn := factorData.lowerExceptionalDynamicEnergySlope_pos
    hlam completion hcard n
  have hn1 := factorData.lowerExceptionalDynamicEnergySlope_pos
    hlam completion hcard (n + 1)
  change 0 < ell n at hn
  change 0 < ell (n + 1) at hn1
  change
    |sixNodeExceptionalAdaptedQuotientKappa f₂' ell (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂' ell n| ≤ 0 * _
  unfold sixNodeExceptionalAdaptedQuotientKappa
  dsimp only [f₂']
  rw [show -(L * ell (n + 1)) / ell (n + 1) = -L by
        rw [neg_div, mul_div_cancel_right₀ L hn1.ne'],
      show -(L * ell n) / ell n = -L by
        rw [neg_div, mul_div_cancel_right₀ L hn.ne']]
  simp

end SixNodeLowerExceptionalFaceCoefficientIntrinsicData

/-! ## Provider adapters -/

/-- A completion-wide upper provider automatically gives the
joint selected-source provider in a block context. -/
theorem sixNodeCompletionUpperFaceCoefficientAndQuotientSelectedDynamicKappaProvider_of_intrinsic
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider : SixNodeCompletionUpperFaceCoefficientIntrinsicProvider
      hlam completion hcard) :
    SixNodeCompletionUpperFaceCoefficientAndQuotientSelectedDynamicKappaProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hsigma
  obtain ⟨source⟩ := provider factorData external hneutral hexternal hside hsigma
  exact source.exists_dominatingDynamicSource_with_selectedKappa
    hlam hblock completion hcard factorData hsigma

/-- Reflected provider adapter. -/
theorem sixNodeCompletionLowerFaceCoefficientAndQuotientSelectedDynamicKappaProvider_of_intrinsic
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    (provider : SixNodeCompletionLowerFaceCoefficientIntrinsicProvider
      hlam completion hcard) :
    SixNodeCompletionLowerFaceCoefficientAndQuotientSelectedDynamicKappaProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData external hneutral
    hexternal hside hrho
  obtain ⟨source⟩ := provider factorData external hneutral hexternal hside hrho
  exact source.exists_dominatingDynamicSource_with_selectedKappa
    hlam hblock completion hcard factorData hrho

end

end ProofProject
