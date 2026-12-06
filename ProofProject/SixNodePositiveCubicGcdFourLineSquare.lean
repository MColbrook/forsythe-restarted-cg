module

public import ProofProject.SixNodePositiveCubicGcdFourLineActual
public import ProofProject.SixNodePositiveTangentCornerJet

@[expose] public section


/-!
# Ordinary-square promotion at a positive cubic-gcd collision

The four actual allocation lines have zero affine factor normal.  The
collision-safe positive corner-jet theorem therefore gives a zero value and
zero full first derivative of each moving-normal increment on all four
lines.  Pulling back to the explicit four-line coordinates and applying the
finite-order Hadamard division promotes this linewise information to an
ordinary square decomposition in the two four-line generators.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Lower moving-normal increment in the four-line/root-`K` chart. -/
def positiveFourLineLowerIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  d.positiveRootKLowerMovingNormalIncrement
    lam base hlam hbasePos hbaseSum hbaseFixed
      (sixNodeCubicGcdFourLineToRootK x)

/-- Upper moving-normal increment in the four-line/root-`K` chart. -/
def positiveFourLineUpperIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  d.positiveRootKUpperMovingNormalIncrement
    lam base hlam hbasePos hbaseSum hbaseFixed
      (sixNodeCubicGcdFourLineToRootK x)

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

theorem positiveFourLineLowerIncrement_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 9 (d.positiveFourLineLowerIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have hcurrent := (contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hbaseFixed hK hrs).1
  have hreturned := (contDiffAt_sixNodePositiveTangentReturnedNormals
    hlam hbasePos hbaseFixed hK hrs).1
  have hout : ContDiffAt ℝ 9
      (sixNodePositiveTangentLowerIncrement lam base) 0 :=
    (hreturned.sub hcurrent).of_le (by norm_num)
  have hinner := d.positiveFourLine_probabilityTangent_contDiffAt_twelve
    hlam hbasePos hbaseSum hbaseFixed
  have hinnerNine := hinner.of_le (show (9 : WithTop ℕ∞) ≤ 12 by norm_num)
  have hinnerZero :
      d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK 0) = 0 := by simp
  have hout' : ContDiffAt ℝ 9
      (sixNodePositiveTangentLowerIncrement lam base)
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK 0)) := by
    rw [hinnerZero]
    exact hout
  have hcomp := hout'.comp 0 hinnerNine
  have heq : d.positiveFourLineLowerIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed =
    sixNodePositiveTangentLowerIncrement lam base ∘
      fun x : SixNodeCubicGcdFourLineSource ↦
        d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK x) := by
    rfl
  rw [heq]
  exact hcomp

theorem positiveFourLineUpperIncrement_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    ContDiffAt ℝ 9 (d.positiveFourLineUpperIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed) 0 := by
  have hcurrent := (contDiffAt_sixNodePositiveTangentCurrentNormals
    hlam hbasePos hbaseFixed hK hrs).2
  have hreturned := (contDiffAt_sixNodePositiveTangentReturnedNormals
    hlam hbasePos hbaseFixed hK hrs).2
  have hout : ContDiffAt ℝ 9
      (sixNodePositiveTangentUpperIncrement lam base) 0 :=
    (hreturned.sub hcurrent).of_le (by norm_num)
  have hinner := d.positiveFourLine_probabilityTangent_contDiffAt_twelve
    hlam hbasePos hbaseSum hbaseFixed
  have hinnerNine := hinner.of_le (show (9 : WithTop ℕ∞) ≤ 12 by norm_num)
  have hinnerZero :
      d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK 0) = 0 := by simp
  have hout' : ContDiffAt ℝ 9
      (sixNodePositiveTangentUpperIncrement lam base)
      (d.positiveRootKProbabilityTangentChart
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK 0)) := by
    rw [hinnerZero]
    exact hout
  have hcomp := hout'.comp 0 hinnerNine
  have heq : d.positiveFourLineUpperIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed =
    sixNodePositiveTangentUpperIncrement lam base ∘
      fun x : SixNodeCubicGcdFourLineSource ↦
        d.positiveRootKProbabilityTangentChart
          hlam hbasePos hbaseSum hbaseFixed
            (sixNodeCubicGcdFourLineToRootK x) := by
    rfl
  rw [heq]
  exact hcomp

/-- Generic transfer from an actual zero-normal allocation line to zero
full jets of both four-line moving-normal increments. -/
private theorem eventually_positiveFourLineIncrement_zeroJets_of_actual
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hactual : ∀ᶠ a in nhds 0,
      SixNodePositiveCubicGcdRootKActualData d lam base
        hlam hbasePos hbaseSum hbaseFixed
          (sixNodeCubicGcdFourLineToRootK (insert a))) :
    ∀ᶠ a in nhds 0,
      (d.positiveFourLineLowerIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed (insert a) = 0 ∧
        fderiv ℝ (d.positiveFourLineLowerIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed) (insert a) = 0) ∧
      (d.positiveFourLineUpperIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed (insert a) = 0 ∧
        fderiv ℝ (d.positiveFourLineUpperIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed) (insert a) = 0) := by
  let phi : SixNodeCubicGcdFourLineSource → SixNodeProbabilityTangent :=
    fun x ↦ d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x)
  have hlowerEq : d.positiveFourLineLowerIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed =
        sixNodePositiveTangentLowerIncrement lam base ∘ phi := by
    rfl
  have hupperEq : d.positiveFourLineUpperIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed =
        sixNodePositiveTangentUpperIncrement lam base ∘ phi := by
    rfl
  have hphi : ContDiffAt ℝ 12 phi 0 := by
    simpa only [phi] using
      d.positiveFourLine_probabilityTangent_contDiffAt_twelve
        hlam hbasePos hbaseSum hbaseFixed
  have hphi0 : phi 0 = 0 := by
    simp [phi]
  have hphiT : Tendsto phi (nhds 0) (nhds 0) := by
    simpa only [hphi0] using hphi.continuousAt.tendsto
  have hphiAlongT : Tendsto (fun a ↦ phi (insert a))
      (nhds 0) (nhds 0) := hphiT.comp hinsert
  have hcorner := eventually_sixNodePositiveTangentMovingNormalIncrement_cornerJets
    hlam hbasePos hbaseSum hbaseFixed hK hrs
  have hcornerAlong := hphiAlongT.eventually hcorner
  have hphiDiff : ∀ᶠ x in nhds 0, DifferentiableAt ℝ phi x :=
    (hphi.eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hphiDiffAlong := hinsert.eventually hphiDiff
  filter_upwards [hactual, hcornerAlong, hphiDiffAlong] with
      a hdata hcornera hphidiff
  let p := sixNodeCubicGcdFourLineToRootK (insert a)
  let z := phi (insert a)
  let w := d.positiveRootKWeightChart
    hlam hbasePos hbaseSum hbaseFixed p
  have hnormalCoeff : sixNodeExplicitFactorNormalCoefficients lam w = 0 := by
    funext j
    change (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ) = 0
    have hz := hdata.normal_zero
    change sixNodeExplicitFactorNormal lam w = 0 at hz
    rw [hz]
    simp
  have hlowerCurrent :
      sixNodePositiveTangentCurrentLowerNormal lam base z = 0 := by
    change sixNodeCleanFactorCoordinateCurrentLowerNormal
      (sixNodeExplicitFactorCoordinates lam w) = 0
    simp [sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates, hnormalCoeff]
  have hupperCurrent :
      sixNodePositiveTangentCurrentUpperNormal lam base z = 0 := by
    change sixNodeCleanFactorCoordinateCurrentUpperNormal
      (sixNodeExplicitFactorCoordinates lam w) = 0
    simp [sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates, hnormalCoeff]
  have hjets := hcornera hlowerCurrent hupperCurrent
  have hlowerComp := hjets.1.2.comp (insert a) hphidiff.hasFDerivAt
  have hupperComp := hjets.2.2.comp (insert a) hphidiff.hasFDerivAt
  have hlowerDeriv : HasFDerivAt
      (d.positiveFourLineLowerIncrement
        lam base hlam hbasePos hbaseSum hbaseFixed)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    rw [hlowerEq]
    simpa only [ContinuousLinearMap.zero_comp] using hlowerComp
  have hupperDeriv : HasFDerivAt
      (d.positiveFourLineUpperIncrement
        lam base hlam hbasePos hbaseSum hbaseFixed)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    rw [hupperEq]
    simpa only [ContinuousLinearMap.zero_comp] using hupperComp
  have hlowerValue : d.positiveFourLineLowerIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed (insert a) = 0 := by
    rw [hlowerEq]
    exact hjets.1.1
  have hupperValue : d.positiveFourLineUpperIncrement
      lam base hlam hbasePos hbaseSum hbaseFixed (insert a) = 0 := by
    rw [hupperEq]
    exact hjets.2.1
  exact ⟨⟨hlowerValue, hlowerDeriv.fderiv⟩,
    ⟨hupperValue, hupperDeriv.fderiv⟩⟩

/-- Both moving-normal increments belong locally to the ordinary square of
the four-line complete-intersection ideal generated by
`((b-c-d)*b, c*d)`. -/
theorem exists_positiveFourLineMovingNormal_pair_sq_decompositions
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    (∃ lowerQuad lowerCross lowerOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContDiffAt ℝ 0 lowerQuad 0 ∧
      ContDiffAt ℝ 0 lowerCross 0 ∧
      ContDiffAt ℝ 0 lowerOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        d.positiveFourLineLowerIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed x =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * lowerQuad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * lowerCross x +
          (x.1.1.2 * x.1.2) ^ 2 * lowerOpposite x) ∧
    (∃ upperQuad upperCross upperOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContDiffAt ℝ 0 upperQuad 0 ∧
      ContDiffAt ℝ 0 upperCross 0 ∧
      ContDiffAt ℝ 0 upperOpposite 0 ∧
      ∀ᶠ x in nhds 0,
        d.positiveFourLineUpperIncrement
            lam base hlam hbasePos hbaseSum hbaseFixed x =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * upperQuad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * upperCross x +
          (x.1.1.2 * x.1.2) ^ 2 * upperOpposite x) := by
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
    rw [show insertAC 0 = 0 by
      ext <;> simp [insertAC]] at ht
    exact ht
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by
      dsimp only [insertAD]
      fun_prop
    have ht := h.tendsto
    rw [show insertAD 0 = 0 by
      ext <;> simp [insertAD]] at ht
    exact ht
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by
      dsimp only [insertBD]
      fun_prop
    have ht := h.tendsto
    rw [show insertBD 0 = 0 by
      ext <;> simp [insertBD]] at ht
    exact ht
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by
      dsimp only [insertBC]
      fun_prop
    have ht := h.tendsto
    rw [show insertBC 0 = 0 by
      ext <;> simp [insertBC]] at ht
    exact ht
  have hactualAC := d.eventually_fourLineAC_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualAD := d.eventually_fourLineAD_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualBD := d.eventually_fourLineBD_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hactualBC := d.eventually_fourLineBC_rootKActualData
    hlam hbasePos hbaseSum hbaseFixed hPzero hself
  have hjetsAC := d.eventually_positiveFourLineIncrement_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hK hrs insertAC hinsertAC
      (by simpa only [insertAC] using hactualAC)
  have hjetsAD := d.eventually_positiveFourLineIncrement_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hK hrs insertAD hinsertAD
      (by simpa only [insertAD] using hactualAD)
  have hjetsBD := d.eventually_positiveFourLineIncrement_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hK hrs insertBD hinsertBD
      (by simpa only [insertBD] using hactualBD)
  have hjetsBC := d.eventually_positiveFourLineIncrement_zeroJets_of_actual
    hlam hbasePos hbaseSum hbaseFixed hK hrs insertBC hinsertBC
      (by simpa only [insertBC] using hactualBC)
  have hlowerSmooth := d.positiveFourLineLowerIncrement_contDiffAt_nine
    hlam hbasePos hbaseSum hbaseFixed hK hrs
  have hupperSmooth := d.positiveFourLineUpperIncrement_contDiffAt_nine
    hlam hbasePos hbaseSum hbaseFixed hK hrs
  have hlowerValueAD : ∀ᶠ kt in nhds 0,
      d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.1.1
  have hlowerLinearAD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.1.2
  have hlowerValueAC : ∀ᶠ kt in nhds 0,
      d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.1.1
  have hlowerLinearAC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.1.2
  have hlowerValueBD : ∀ᶠ kt in nhds 0,
      d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.1.1
  have hlowerLinearBD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.1.2
  have hlowerValueBC : ∀ᶠ kt in nhds 0,
      d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.1.1
  have hlowerLinearBC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.1.2
  have hupperValueAD : ∀ᶠ kt in nhds 0,
      d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.2.1
  have hupperLinearAD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertAD kt) = 0 :=
    hjetsAD.mono fun _ h ↦ h.2.2
  have hupperValueAC : ∀ᶠ kt in nhds 0,
      d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.2.1
  have hupperLinearAC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertAC kt) = 0 :=
    hjetsAC.mono fun _ h ↦ h.2.2
  have hupperValueBD : ∀ᶠ kt in nhds 0,
      d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.2.1
  have hupperLinearBD : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertBD kt) = 0 :=
    hjetsBD.mono fun _ h ↦ h.2.2
  have hupperValueBC : ∀ᶠ kt in nhds 0,
      d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.2.1
  have hupperLinearBC : ∀ᶠ kt in nhds 0,
      fderiv ℝ (d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed) (insertBC kt) = 0 :=
    hjetsBC.mono fun _ h ↦ h.2.2
  have hparameterZero :
      ((0 : Fin 2 → ℝ), (0 : ℝ)) =
        (0 : (Fin 2 → ℝ) × ℝ) := rfl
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
  exact ⟨⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecomp⟩,
    ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecomp⟩⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
