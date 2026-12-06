module

public import ProofProject.SixNodeOneFaceCubicGcdFourLineActual
public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardConditional
public import ProofProject.FourLineAllBranchSquareDivision
public import ProofProject.SixNodeOneFaceMovingNormalJets

@[expose] public section


/-!
# Ordinary-square promotion on the signed one-face four-line chart

The four explicit allocation lines have zero current factor normal.  The
one-face corner-jet theorem then gives zero value and zero complete first jet
of both returned-normal increments on every line.  Pullback through the
regular signed four-line chart and finite-order Hadamard division promotes
this linewise information to the ordinary square of
`((b-c-d) * b, c * d)`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

theorem oneFaceFourLineLowerIncrement_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 9
      (d.oneFaceFourLineLowerIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hcurrent := (analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs).1
  have hreturned := (analyticAt_sixNodeOneFaceReturnedMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs).1
  have houtTop : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p)
      (sixNodeOneFaceWeightChartOrigin alpha) :=
    (hreturned.sub hcurrent).contDiffAt
  have hout := houtTop.of_le
    (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hinner := d.oneFaceFourLineChart_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hinnerNine := hinner.of_le
    (show (9 : WithTop ℕ∞) ≤ 12 by norm_num)
  have hout' : ContDiffAt ℝ 9
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p)
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed 0) := by
    rw [d.oneFaceFourLineChart_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed]
    exact hout
  have hcomp := hout'.comp
    (f := d.oneFaceFourLineChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 hinnerNine
  change ContDiffAt ℝ 9
    (fun x ↦ sixNodeOneFaceReturnedLowerMovingNormal
        lam base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed x) -
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed x)) 0
  exact hcomp

theorem oneFaceFourLineUpperIncrement_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 9
      (d.oneFaceFourLineUpperIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hcurrent := (analyticAt_sixNodeOneFaceCurrentMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hK hrs).2
  have hreturned := (analyticAt_sixNodeOneFaceReturnedMovingNormals
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hdetNext
      henergyNext hfixed hK hrs).2
  have houtTop : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p)
      (sixNodeOneFaceWeightChartOrigin alpha) :=
    (hreturned.sub hcurrent).contDiffAt
  have hout := houtTop.of_le
    (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hinner := d.oneFaceFourLineChart_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hinnerNine := hinner.of_le
    (show (9 : WithTop ℕ∞) ≤ 12 by norm_num)
  have hout' : ContDiffAt ℝ 9
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p)
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed 0) := by
    rw [d.oneFaceFourLineChart_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed]
    exact hout
  have hcomp := hout'.comp
    (f := d.oneFaceFourLineChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 hinnerNine
  change ContDiffAt ℝ 9
    (fun x ↦ sixNodeOneFaceReturnedUpperMovingNormal
        lam base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed x) -
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed x)) 0
  exact hcomp

/-- Pulling a fixed-factor allocation family through the signed four-line
chart transfers the source corner-jet theorem to the two returned-normal
increments. -/
theorem eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hnormal : ∀ᶠ a in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed (insert a))) = 0) :
    ∀ᶠ a in nhds 0,
      (d.oneFaceFourLineLowerIncrement lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed (insert a) = 0 ∧
        fderiv ℝ (d.oneFaceFourLineLowerIncrement lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed) (insert a) = 0) ∧
      (d.oneFaceFourLineUpperIncrement lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed (insert a) = 0 ∧
        fderiv ℝ (d.oneFaceFourLineUpperIncrement lam base alpha pivot
            hlam hap hbaseAlpha hsum hdet henergy hfixed) (insert a) = 0) := by
  let phi : SixNodeCubicGcdFourLineSource →
      SixNodeOneFaceWeightChartSpace alpha :=
    d.oneFaceFourLineChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  let lower : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p -
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p
  let upper : SixNodeOneFaceWeightChartSpace alpha → ℝ := fun p ↦
    sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p -
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p
  have hphi : ContDiffAt ℝ 12 phi 0 := by
    exact d.oneFaceFourLineChart_contDiffAt_twelve
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hphi0 : phi 0 = sixNodeOneFaceWeightChartOrigin alpha := by
    exact d.oneFaceFourLineChart_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hphiT : Tendsto phi (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hphi0] using hphi.continuousAt.tendsto
  have hphiAlongT := hphiT.comp hinsert
  have hcorner := eventually_sixNodeOneFaceMovingNormalIncrement_cornerJets
    (alpha := alpha) (pivot := pivot) hlam hap hbaseAlpha hbaseRetained
      hsum hdet henergy hdetNext henergyNext hK hrs
  have hcornerAlong := hphiAlongT.eventually hcorner
  have hphiDiff : ∀ᶠ x in nhds 0, DifferentiableAt ℝ phi x :=
    (hphi.eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hphiDiffAlong := hinsert.eventually hphiDiff
  filter_upwards [hnormal, hcornerAlong, hphiDiffAlong] with
      a hnorm hcornera hphidiff
  have hlowerCurrent : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot (phi (insert a)) = 0 := by
    simp [sixNodeOneFaceCurrentLowerMovingNormal, phi, hnorm]
  have hupperCurrent : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot (phi (insert a)) = 0 := by
    simp [sixNodeOneFaceCurrentUpperMovingNormal, phi, hnorm]
  have hjets := hcornera hlowerCurrent hupperCurrent
  have hlowerComp := hjets.1.2.comp (insert a) hphidiff.hasFDerivAt
  have hupperComp := hjets.2.2.comp (insert a) hphidiff.hasFDerivAt
  have hlowerDeriv : HasFDerivAt
      (d.oneFaceFourLineLowerIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    change HasFDerivAt (lower ∘ phi) 0 (insert a)
    simpa only [ContinuousLinearMap.zero_comp] using hlowerComp
  have hupperDeriv : HasFDerivAt
      (d.oneFaceFourLineUpperIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    change HasFDerivAt (upper ∘ phi) 0 (insert a)
    simpa only [ContinuousLinearMap.zero_comp] using hupperComp
  refine ⟨⟨?_, hlowerDeriv.fderiv⟩, ⟨?_, hupperDeriv.fderiv⟩⟩
  · change lower (phi (insert a)) = 0
    exact hjets.1.1
  · change upper (phi (insert a)) = 0
    exact hjets.2.1

/-- Both signed one-face moving-normal increments belong locally to the
ordinary square of the complete-intersection ideal generated by
`((b-c-d)*b,c*d)`. -/
theorem nonempty_oneFaceFourLineReturnedNormalPairSquareData
    {lam base : Fin 6 → ℝ}
    {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    Nonempty (d.OneFaceFourLineReturnedNormalPairSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) := by
  let insertAC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), kt.2)
  let insertAD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), kt.2)
  let insertBD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), 0)
  let insertBC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by
      dsimp only [insertAC]
      fun_prop
    have ht := h.tendsto
    rw [show insertAC 0 = 0 by ext <;> simp [insertAC]] at ht
    exact ht
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by
      dsimp only [insertAD]
      fun_prop
    have ht := h.tendsto
    rw [show insertAD 0 = 0 by ext <;> simp [insertAD]] at ht
    exact ht
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by
      dsimp only [insertBD]
      fun_prop
    have ht := h.tendsto
    rw [show insertBD 0 = 0 by ext <;> simp [insertBD]] at ht
    exact ht
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by
      dsimp only [insertBC]
      fun_prop
    have ht := h.tendsto
    rw [show insertBC 0 = 0 by ext <;> simp [insertBC]] at ht
    exact ht
  have hnormalAC := d.eventually_oneFaceFourLineAC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalAD := d.eventually_oneFaceFourLineAD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBD := d.eventually_oneFaceFourLineBD_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hnormalBC := d.eventually_oneFaceFourLineBC_factorNormal_zero
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hself
  have hjetsAC := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertAC hinsertAC
      (by simpa only [insertAC] using hnormalAC)
  have hjetsAD := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertAD hinsertAD
      (by simpa only [insertAD] using hnormalAD)
  have hjetsBD := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertBD hinsertBD
      (by simpa only [insertBD] using hnormalBD)
  have hjetsBC := eventually_oneFaceFourLineIncrement_zeroJets_of_factorNormal
    d hlam hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext
      henergyNext hfixed hK hrs insertBC hinsertBC
      (by simpa only [insertBC] using hnormalBC)
  have hlowerSmooth := d.oneFaceFourLineLowerIncrement_contDiffAt_nine
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hK hrs
  have hupperSmooth := d.oneFaceFourLineUpperIncrement_contDiffAt_nine
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hK hrs
  have hlowerValueAD : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.1.1
  have hlowerLinearAD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.1.2
  have hlowerValueAC : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.1.1
  have hlowerLinearAC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.1.2
  have hlowerValueBD : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.1.1
  have hlowerLinearBD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.1.2
  have hlowerValueBC : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.1.1
  have hlowerLinearBC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineLowerIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.1.2
  have hupperValueAD : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.2.1
  have hupperLinearAD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.2.2
  have hupperValueAC : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.2.1
  have hupperLinearAC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.2.2
  have hupperValueBD : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.2.1
  have hupperLinearBD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.2.2
  have hupperValueBC : ∀ᶠ kt in nhds 0,
      d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.2.1
  have hupperLinearBC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.oneFaceFourLineUpperIncrement lam base alpha pivot
          hlam hap hbaseAlpha hsum hdet henergy hfixed) (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.2.2
  have hparameterZero :
      ((0 : Fin 2 → ℝ), (0 : ℝ)) =
        (0 : (Fin 2 → ℝ) × ℝ) := rfl
  have hsourceZero :
      ((((0 : Fin 2 → ℝ), (0 : ℝ)), (0 : ℝ)), (0 : ℝ)) =
        (0 : SixNodeCubicGcdFourLineSource) := rfl
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecomp⟩ :=
    exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (p₀ := 0) hlowerSmooth
      (by simpa only [insertAD, hparameterZero] using hlowerValueAD)
      (by simpa only [insertAD, hparameterZero] using hlowerLinearAD)
      (by simpa only [insertAC, hparameterZero] using hlowerValueAC)
      (by simpa only [insertAC, hparameterZero] using hlowerLinearAC)
      (by simpa only [insertBD, hparameterZero] using hlowerValueBD)
      (by simpa only [insertBD, hparameterZero] using hlowerLinearBD)
      (by simpa only [insertBC, hparameterZero] using hlowerValueBC)
      (by simpa only [insertBC, hparameterZero] using hlowerLinearBC)
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecomp⟩ :=
    exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (p₀ := 0) hupperSmooth
      (by simpa only [insertAD, hparameterZero] using hupperValueAD)
      (by simpa only [insertAD, hparameterZero] using hupperLinearAD)
      (by simpa only [insertAC, hparameterZero] using hupperValueAC)
      (by simpa only [insertAC, hparameterZero] using hupperLinearAC)
      (by simpa only [insertBD, hparameterZero] using hupperValueBD)
      (by simpa only [insertBD, hparameterZero] using hupperLinearBD)
      (by simpa only [insertBC, hparameterZero] using hupperValueBC)
      (by simpa only [insertBC, hparameterZero] using hupperLinearBC)
  refine ⟨{
    lowerQuad := lowerQuad
    lowerCross := lowerCross
    lowerOpposite := lowerOpposite
    upperQuad := upperQuad
    upperCross := upperCross
    upperOpposite := upperOpposite
    lowerQuad_continuousAt := hlowerQuad.continuousAt
    lowerCross_continuousAt := hlowerCross.continuousAt
    lowerOpposite_continuousAt := hlowerOpposite.continuousAt
    upperQuad_continuousAt := hupperQuad.continuousAt
    upperCross_continuousAt := hupperCross.continuousAt
    upperOpposite_continuousAt := hupperOpposite.continuousAt
    lower_square := ?_
    upper_square := ?_ }⟩
  · simpa only [hsourceZero,
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hlowerDecomp
  · simpa only [hsourceZero,
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator] using hupperDecomp

end SixNodeCubicGcdSplitRootData

end

end ProofProject
