module

public import ProofProject.SixNodePositiveCubicGcdFourLineActual
public import ProofProject.SixNodePositiveCubicGcdGeneratorChange
public import ProofProject.SixNodePositiveRootIncrementCornerJet

@[expose] public section


/-!
# Actual-primary ordinary squares at a positive self-dual collision

The positive cubic-gcd allocation chart has four fixed-factor
lines. The collision-safe corner-jet theorem applies to the normalized
root remainder, not only to the moving-normal increment. Pulling that
remainder back to the four-line chart and dividing by the complete
intersection therefore gives the ordinary square needed for the
actual-primary colon.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Lower normalized-root remainder in the positive four-line chart. -/
def positiveFourLineLowerActualPrimaryRemainder
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  let p := d.positiveRootKProbabilityTangentChart
    hlam hbasePos hbaseSum hbaseFixed
      (sixNodeCubicGcdFourLineToRootK x)
  sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p -
    sixNodePositiveTangentCurrentLowerNormal lam base p *
      sixNodePositiveTangentLowerRootRegularizedPrincipal lam base p

/-- Upper normalized-root remainder in the positive four-line chart. -/
def positiveFourLineUpperActualPrimaryRemainder
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  let p := d.positiveRootKProbabilityTangentChart
    hlam hbasePos hbaseSum hbaseFixed
      (sixNodeCubicGcdFourLineToRootK x)
  sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p -
    sixNodePositiveTangentCurrentUpperNormal lam base p *
      sixNodePositiveTangentUpperRootRegularizedPrincipal lam base p

private theorem positiveFourLine_probabilityTangent_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12 (fun x : SixNodeCubicGcdFourLineSource ↦
      d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK x)) 0 := by
  have hinner : ContDiffAt ℝ 12 sixNodeCubicGcdFourLineToRootK 0 :=
    (contDiff_sixNodeCubicGcdFourLineToRootK 12).contDiffAt
  have hout : ContDiffAt ℝ 12
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed)
      (sixNodeCubicGcdFourLineToRootK 0) := by
    rw [sixNodeCubicGcdFourLineToRootK_zero]
    exact d.positiveRootKProbabilityTangentChart_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed
  exact hout.comp 0 hinner

theorem positiveFourLineActualPrimaryRemainders_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    ContDiffAt ℝ 9
        (d.positiveFourLineLowerActualPrimaryRemainder
          lam base hlam hbasePos hbaseSum hbaseFixed) 0 ∧
      ContDiffAt ℝ 9
        (d.positiveFourLineUpperActualPrimaryRemainder
          lam base hlam hbasePos hbaseSum hbaseFixed) 0 := by
  obtain ⟨_hrho, _hsigma, _hlowerDelta, _hupperDelta, hlowerQ,
      hupperQ, hlowerL, hupperL⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hlam hdet henergy hdetNext henergyNext hbaseFixed hK hrs
        hlowerGap hupperGap
  obtain ⟨hlowerZ, hupperZ⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hlam hbasePos hbaseFixed hK hrs
  let phi : SixNodeCubicGcdFourLineSource → SixNodeProbabilityTangent :=
    fun x ↦ d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x)
  have hphi : ContDiffAt ℝ 9 phi 0 := by
    exact (d.positiveFourLine_probabilityTangent_contDiffAt_twelve
      hlam hbasePos hbaseSum hbaseFixed).of_le (by norm_num)
  have hphi0 : phi 0 = 0 := by simp [phi]
  have lowerOuter : ContDiffAt ℝ 9
      (fun p : SixNodeProbabilityTangent ↦
        sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p -
          sixNodePositiveTangentCurrentLowerNormal lam base p *
            sixNodePositiveTangentLowerRootRegularizedPrincipal lam base p)
      (phi 0) := by
    rw [hphi0]
    exact (hlowerQ.sub (hlowerZ.mul hlowerL)).of_le (by norm_num)
  have upperOuter : ContDiffAt ℝ 9
      (fun p : SixNodeProbabilityTangent ↦
        sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p -
          sixNodePositiveTangentCurrentUpperNormal lam base p *
            sixNodePositiveTangentUpperRootRegularizedPrincipal lam base p)
      (phi 0) := by
    rw [hphi0]
    exact (hupperQ.sub (hupperZ.mul hupperL)).of_le (by norm_num)
  constructor
  · change ContDiffAt ℝ 9 (fun x : SixNodeCubicGcdFourLineSource ↦
      sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base
          (phi x) -
        sixNodePositiveTangentCurrentLowerNormal lam base (phi x) *
          sixNodePositiveTangentLowerRootRegularizedPrincipal lam base
            (phi x)) 0
    exact lowerOuter.comp 0 hphi
  · change ContDiffAt ℝ 9 (fun x : SixNodeCubicGcdFourLineSource ↦
      sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base
          (phi x) -
        sixNodePositiveTangentCurrentUpperNormal lam base (phi x) *
          sixNodePositiveTangentUpperRootRegularizedPrincipal lam base
            (phi x)) 0
    exact upperOuter.comp 0 hphi

/-- Actual allocation data turns the positive corner jets into zero full
jets for both normalized-root remainders on any of the four lines. -/
private theorem eventually_positiveFourLineActualPrimaryRemainder_zeroJets_of_actual
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma ≠ 0)
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hactual : ∀ᶠ a in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK (insert a))) :
    ∀ᶠ a in nhds 0,
      (d.positiveFourLineLowerActualPrimaryRemainder
            lam base hlam hbasePos hbaseSum hbaseFixed (insert a) = 0 ∧
        fderiv ℝ (d.positiveFourLineLowerActualPrimaryRemainder
            lam base hlam hbasePos hbaseSum hbaseFixed) (insert a) = 0) ∧
      (d.positiveFourLineUpperActualPrimaryRemainder
            lam base hlam hbasePos hbaseSum hbaseFixed (insert a) = 0 ∧
        fderiv ℝ (d.positiveFourLineUpperActualPrimaryRemainder
            lam base hlam hbasePos hbaseSum hbaseFixed) (insert a) = 0) := by
  let phi : SixNodeCubicGcdFourLineSource → SixNodeProbabilityTangent :=
    fun x ↦ d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x)
  let lower : SixNodeProbabilityTangent → ℝ := fun p ↦
    sixNodePositiveTangentLowerRootGapNormalizedIncrement lam base p -
      sixNodePositiveTangentCurrentLowerNormal lam base p *
        sixNodePositiveTangentLowerRootRegularizedPrincipal lam base p
  let upper : SixNodeProbabilityTangent → ℝ := fun p ↦
    sixNodePositiveTangentUpperRootGapNormalizedIncrement lam base p -
      sixNodePositiveTangentCurrentUpperNormal lam base p *
        sixNodePositiveTangentUpperRootRegularizedPrincipal lam base p
  have hlowerEq : d.positiveFourLineLowerActualPrimaryRemainder
      lam base hlam hbasePos hbaseSum hbaseFixed = lower ∘ phi := by rfl
  have hupperEq : d.positiveFourLineUpperActualPrimaryRemainder
      lam base hlam hbasePos hbaseSum hbaseFixed = upper ∘ phi := by rfl
  have hphi : ContDiffAt ℝ 12 phi 0 := by
    simpa only [phi] using
      d.positiveFourLine_probabilityTangent_contDiffAt_twelve
        hlam hbasePos hbaseSum hbaseFixed
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hphiT : Tendsto phi (nhds 0) (nhds 0) := by
    simpa only [hphi0] using hphi.continuousAt.tendsto
  have hphiAlongT : Tendsto (fun a ↦ phi (insert a))
      (nhds 0) (nhds 0) := hphiT.comp hinsert
  have hlowerCorner :=
    eventually_sixNodePositiveTangentLowerRootGapNormalizedRemainder_corner_jet
      hlam hbasePos hbaseSum hdet henergy hdetNext henergyNext hbaseFixed
        hK hrs hlowerGap hupperGap
  have hupperCorner :=
    eventually_sixNodePositiveTangentUpperRootGapNormalizedRemainder_corner_jet
      hlam hbasePos hbaseSum hdet henergy hdetNext henergyNext hbaseFixed
        hK hrs hlowerGap hupperGap
  have hcornerAlong := hphiAlongT.eventually
    (hlowerCorner.and hupperCorner)
  obtain ⟨_hrho, _hsigma, _hlowerDelta, _hupperDelta, hlowerQ,
      hupperQ, hlowerL, hupperL⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hlam hdet henergy hdetNext henergyNext hbaseFixed hK hrs
        hlowerGap hupperGap
  obtain ⟨hlowerZ, hupperZ⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hlam hbasePos hbaseFixed hK hrs
  have hlowerSmooth : ContDiffAt ℝ 1 lower 0 := by
    exact (hlowerQ.sub (hlowerZ.mul hlowerL)).of_le (by norm_num)
  have hupperSmooth : ContDiffAt ℝ 1 upper 0 := by
    exact (hupperQ.sub (hupperZ.mul hupperL)).of_le (by norm_num)
  have hlowerDiff : ∀ᶠ p in nhds 0, DifferentiableAt ℝ lower p :=
    (hlowerSmooth.eventually (by norm_num)).mono fun _ hp ↦
      hp.differentiableAt (by norm_num)
  have hupperDiff : ∀ᶠ p in nhds 0, DifferentiableAt ℝ upper p :=
    (hupperSmooth.eventually (by norm_num)).mono fun _ hp ↦
      hp.differentiableAt (by norm_num)
  have hlowerDiffAlong := hphiAlongT.eventually hlowerDiff
  have hupperDiffAlong := hphiAlongT.eventually hupperDiff
  have hphiDiff : ∀ᶠ x in nhds 0, DifferentiableAt ℝ phi x :=
    (hphi.eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hphiDiffAlong := hinsert.eventually hphiDiff
  filter_upwards [hactual, hcornerAlong, hphiDiffAlong,
      hlowerDiffAlong, hupperDiffAlong] with
      a hdata hcorner hphidiff hlowerdiff hupperdiff
  have hnormal := d.positiveFourLineCurrentNormals_eq_zero_of_actual
    hlam hbasePos hbaseSum hbaseFixed (insert a) hdata
  have hlowerCornerAt := hcorner.1 hnormal.1 hnormal.2
  have hupperCornerAt := hcorner.2 hnormal.2 hnormal.1
  have hlowerHas : HasFDerivAt lower
      (0 : SixNodeProbabilityTangent →L[ℝ] ℝ) (phi (insert a)) := by
    have hderiv : fderiv ℝ lower (phi (insert a)) = 0 := by
      simpa only [lower] using hlowerCornerAt.2
    rw [← hderiv]
    exact hlowerdiff.hasFDerivAt
  have hupperHas : HasFDerivAt upper
      (0 : SixNodeProbabilityTangent →L[ℝ] ℝ) (phi (insert a)) := by
    have hderiv : fderiv ℝ upper (phi (insert a)) = 0 := by
      simpa only [upper] using hupperCornerAt.2
    rw [← hderiv]
    exact hupperdiff.hasFDerivAt
  have hlowerComp := hlowerHas.comp (insert a) hphidiff.hasFDerivAt
  have hupperComp := hupperHas.comp (insert a) hphidiff.hasFDerivAt
  have hlowerDeriv : HasFDerivAt
      (d.positiveFourLineLowerActualPrimaryRemainder
        lam base hlam hbasePos hbaseSum hbaseFixed)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    rw [hlowerEq]
    simpa only [ContinuousLinearMap.zero_comp] using hlowerComp
  have hupperDeriv : HasFDerivAt
      (d.positiveFourLineUpperActualPrimaryRemainder
        lam base hlam hbasePos hbaseSum hbaseFixed)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    rw [hupperEq]
    simpa only [ContinuousLinearMap.zero_comp] using hupperComp
  exact ⟨⟨by simpa only [hlowerEq, Function.comp_apply, lower] using
      hlowerCornerAt.1, hlowerDeriv.fderiv⟩,
    ⟨by simpa only [hupperEq, Function.comp_apply, upper] using
      hupperCornerAt.1, hupperDeriv.fderiv⟩⟩

/-- Both normalized-root remainders belong locally to the ordinary square
of the four-line complete-intersection ideal. -/
theorem exists_positiveFourLineActualPrimary_pair_sq_decompositions
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hlowerGap : sixNodeLowerRootGapWeight lam rho ≠ 0)
    (hupperGap : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    (∃ lowerQuad lowerCross lowerOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContDiffAt ℝ 0 lowerQuad 0 ∧
      ContDiffAt ℝ 0 lowerCross 0 ∧
      ContDiffAt ℝ 0 lowerOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        d.positiveFourLineLowerActualPrimaryRemainder
            lam base hlam hbasePos hbaseSum hbaseFixed x =
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x ^ 2 * lowerQuad x +
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x *
              sixNodePositiveCubicGcdFourLineOppositeGenerator x * lowerCross x +
          sixNodePositiveCubicGcdFourLineOppositeGenerator x ^ 2 * lowerOpposite x) ∧
    (∃ upperQuad upperCross upperOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContDiffAt ℝ 0 upperQuad 0 ∧
      ContDiffAt ℝ 0 upperCross 0 ∧
      ContDiffAt ℝ 0 upperOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        d.positiveFourLineUpperActualPrimaryRemainder
            lam base hlam hbasePos hbaseSum hbaseFixed x =
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x ^ 2 * upperQuad x +
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x *
              sixNodePositiveCubicGcdFourLineOppositeGenerator x * upperCross x +
          sixNodePositiveCubicGcdFourLineOppositeGenerator x ^ 2 * upperOpposite x) := by
  let insertAC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, kt.2), 0), kt.2)
  let insertAD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, 0), kt.2), kt.2)
  let insertBD : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, 0), kt.2), 0)
  let insertBC : ((Fin 2 → ℝ) × ℝ) →
      SixNodeCubicGcdFourLineSource := fun kt ↦ (((kt.1, kt.2), 0), 0)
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
  have hactualAC := d.eventually_fourLineAC_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualAD := d.eventually_fourLineAD_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualBD := d.eventually_fourLineBD_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualBC := d.eventually_fourLineBC_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hjetsAC := d.eventually_positiveFourLineActualPrimaryRemainder_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hdet henergy hdetNext henergyNext
      hK hrs hlowerGap hupperGap insertAC hinsertAC
        (by simpa only [insertAC] using hactualAC)
  have hjetsAD := d.eventually_positiveFourLineActualPrimaryRemainder_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hdet henergy hdetNext henergyNext
      hK hrs hlowerGap hupperGap insertAD hinsertAD
        (by simpa only [insertAD] using hactualAD)
  have hjetsBD := d.eventually_positiveFourLineActualPrimaryRemainder_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hdet henergy hdetNext henergyNext
      hK hrs hlowerGap hupperGap insertBD hinsertBD
        (by simpa only [insertBD] using hactualBD)
  have hjetsBC := d.eventually_positiveFourLineActualPrimaryRemainder_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hdet henergy hdetNext henergyNext
      hK hrs hlowerGap hupperGap insertBC hinsertBC
        (by simpa only [insertBC] using hactualBC)
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    d.positiveFourLineActualPrimaryRemainders_contDiffAt_nine
      hlam hbasePos hbaseSum hbaseFixed hdet henergy hdetNext henergyNext
        hK hrs hlowerGap hupperGap
  have hparameterZero : ((0 : Fin 2 → ℝ), (0 : ℝ)) =
      (0 : (Fin 2 → ℝ) × ℝ) := rfl
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecomp⟩ :=
    exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (p₀ := 0) hlowerSmooth
      (by simpa only [insertAD, hparameterZero] using hjetsAD.mono fun _ h ↦ h.1.1)
      (by simpa only [insertAD, hparameterZero] using hjetsAD.mono fun _ h ↦ h.1.2)
      (by simpa only [insertAC, hparameterZero] using hjetsAC.mono fun _ h ↦ h.1.1)
      (by simpa only [insertAC, hparameterZero] using hjetsAC.mono fun _ h ↦ h.1.2)
      (by simpa only [insertBD, hparameterZero] using hjetsBD.mono fun _ h ↦ h.1.1)
      (by simpa only [insertBD, hparameterZero] using hjetsBD.mono fun _ h ↦ h.1.2)
      (by simpa only [insertBC, hparameterZero] using hjetsBC.mono fun _ h ↦ h.1.1)
      (by simpa only [insertBC, hparameterZero] using hjetsBC.mono fun _ h ↦ h.1.2)
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecomp⟩ :=
    exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (p₀ := 0) hupperSmooth
      (by simpa only [insertAD, hparameterZero] using hjetsAD.mono fun _ h ↦ h.2.1)
      (by simpa only [insertAD, hparameterZero] using hjetsAD.mono fun _ h ↦ h.2.2)
      (by simpa only [insertAC, hparameterZero] using hjetsAC.mono fun _ h ↦ h.2.1)
      (by simpa only [insertAC, hparameterZero] using hjetsAC.mono fun _ h ↦ h.2.2)
      (by simpa only [insertBD, hparameterZero] using hjetsBD.mono fun _ h ↦ h.2.1)
      (by simpa only [insertBD, hparameterZero] using hjetsBD.mono fun _ h ↦ h.2.2)
      (by simpa only [insertBC, hparameterZero] using hjetsBC.mono fun _ h ↦ h.2.1)
      (by simpa only [insertBC, hparameterZero] using hjetsBC.mono fun _ h ↦ h.2.2)
  refine ⟨⟨lowerQuad, lowerCross, lowerOpposite, hlowerQuad,
      hlowerCross, hlowerOpposite, ?_⟩,
    ⟨upperQuad, upperCross, upperOpposite, hupperQuad,
      hupperCross, hupperOpposite, ?_⟩⟩
  · change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
      nhds (((0, 0), 0), 0), _
    simpa only [sixNodePositiveCubicGcdFourLinePrimaryGenerator,
      sixNodePositiveCubicGcdFourLineOppositeGenerator] using hlowerDecomp
  · change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
      nhds (((0, 0), 0), 0), _
    simpa only [sixNodePositiveCubicGcdFourLinePrimaryGenerator,
      sixNodePositiveCubicGcdFourLineOppositeGenerator] using hupperDecomp

end SixNodeCubicGcdSplitRootData

end

end ProofProject
