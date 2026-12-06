module

public import ProofProject.AnalyticMonicQuadraticFiniteDivision
public import ProofProject.AnalyticFourLineMonicQuadraticDivisionBoundary
public import ProofProject.AnalyticImplicitFunction

@[expose] public section


/-!
# Analytic preparation of the variable four-line quadratic

The scaled companion construction gives remainders which depend
analytically on the two coefficients of a candidate passive monic
quadratic.  The remainder equations have the exact right derivative
`(A,B) |-> (-B,A)` at the origin, so the analytic implicit-function
theorem selects the prepared coefficients.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 1500000

/-- Passive variables together with candidate linear and constant
coefficients `(A,B)`. -/
abbrev FinFourQuadraticPreparationParameter :=
  (Fin 3 → ℝ) × (ℝ × ℝ)

/-- Add the distinguished scalar variable `b`. -/
abbrev FinFourQuadraticPreparationSource :=
  FinFourQuadraticPreparationParameter × ℝ

def finFourPreparationPassiveCLM :
    FinFourQuadraticPreparationParameter →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (ℝ × ℝ)

def finFourPreparationLinearCoeffCLM :
    FinFourQuadraticPreparationParameter →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ ∘L
    ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ)

def finFourPreparationConstantCoeffCLM :
    FinFourQuadraticPreparationParameter →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ ∘L
    ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × ℝ)

def finFourPreparationSourceParameterCLM :
    FinFourQuadraticPreparationSource →L[ℝ]
      FinFourQuadraticPreparationParameter :=
  ContinuousLinearMap.fst ℝ FinFourQuadraticPreparationParameter ℝ

def finFourPreparationDistinguishedCLM :
    FinFourQuadraticPreparationSource →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ FinFourQuadraticPreparationParameter ℝ

def finFourPreparationPoint
    (y : FinFourQuadraticPreparationSource) : Fin 4 → ℝ :=
  finFourJoin y.1.1 y.2

theorem analyticAt_finFourPreparationParameterPoint :
    AnalyticAt ℝ
      (fun z : FinFourQuadraticPreparationParameter ↦
        finFourJoin z.1 0) 0 := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ
      (fun z : FinFourQuadraticPreparationParameter ↦ z.1 0) 0
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) ∘L
      finFourPreparationPassiveCLM).analyticAt 0
  · change AnalyticAt ℝ
      (fun z : FinFourQuadraticPreparationParameter ↦ z.1 1) 0
    exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) ∘L
      finFourPreparationPassiveCLM).analyticAt 0
  · change AnalyticAt ℝ
      (fun z : FinFourQuadraticPreparationParameter ↦ z.1 2) 0
    exact ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) ∘L
      finFourPreparationPassiveCLM).analyticAt 0
  · exact analyticAt_const

theorem analyticAt_finFourPreparationPoint :
    AnalyticAt ℝ finFourPreparationPoint 0 := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ
      (fun y : FinFourQuadraticPreparationSource ↦ y.1.1 0) 0
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) ∘L
      finFourPreparationPassiveCLM ∘L
      finFourPreparationSourceParameterCLM).analyticAt 0
  · change AnalyticAt ℝ
      (fun y : FinFourQuadraticPreparationSource ↦ y.1.1 1) 0
    exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) ∘L
      finFourPreparationPassiveCLM ∘L
      finFourPreparationSourceParameterCLM).analyticAt 0
  · change AnalyticAt ℝ
      (fun y : FinFourQuadraticPreparationSource ↦ y.1.1 2) 0
    exact ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)) ∘L
      finFourPreparationPassiveCLM ∘L
      finFourPreparationSourceParameterCLM).analyticAt 0
  · change AnalyticAt ℝ
      (fun y : FinFourQuadraticPreparationSource ↦ y.2) 0
    exact finFourPreparationDistinguishedCLM.analyticAt 0

@[simp]
theorem finFourPreparationPoint_zero :
    finFourPreparationPoint 0 = 0 := by
  simp [finFourPreparationPoint]

/-- The canonical companion remainders of an arbitrary analytic germ,
analytic jointly in the passive variables and both candidate quadratic
coefficients. -/
theorem exists_analyticAt_finFour_monicQuadratic_remainder_family
    {t : (Fin 4 → ℝ) → ℝ} (ht : AnalyticAt ℝ t 0) :
    ∃ (q : FinFourQuadraticPreparationSource → ℝ)
      (t0 t1 : FinFourQuadraticPreparationParameter → ℝ),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ t0 0 ∧
        AnalyticAt ℝ t1 0 ∧
        ∀ᶠ y in nhds (0 : FinFourQuadraticPreparationSource),
          t (finFourPreparationPoint y) =
            (y.2 ^ 2 - y.1.2.1 * y.2 + y.1.2.2) * q y +
              t0 y.1 + y.2 * t1 y.1 := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨r, hr, hbase2, hbase3⟩ :=
    exists_nonzero_scaledCompanion_inputs_mem_radius p hp.radius_pos
  let C : FinFourQuadraticPreparationParameter →
      (Fin 4 → RealEnd 2) :=
    fun z ↦ scaledMonicQuadraticCompanionEndInput
      (finFourJoin z.1 0) z.2.1 z.2.2 r
  let D : FinFourQuadraticPreparationSource →
      (Fin 4 → RealEnd 3) :=
    fun y ↦ scaledMonicQuadraticDividedDifferenceEndInput
      (finFourPreparationPoint y) y.1.2.1 y.1.2.2 r r
  let q : FinFourQuadraticPreparationSource → ℝ :=
    fun y ↦ endEntryCLM 0 1
      ((freeLift (A := RealEnd 3) p).sum (D y)) / (r * r)
  let t0 : FinFourQuadraticPreparationParameter → ℝ :=
    fun z ↦ endEntryCLM 0 0
      ((freeLift (A := RealEnd 2) p).sum (C z))
  let t1 : FinFourQuadraticPreparationParameter → ℝ :=
    fun z ↦ endEntryCLM 1 0
      ((freeLift (A := RealEnd 2) p).sum (C z)) / r
  have hA : AnalyticAt ℝ
      (fun z : FinFourQuadraticPreparationParameter ↦ z.2.1) 0 := by
    exact finFourPreparationLinearCoeffCLM.analyticAt 0
  have hB : AnalyticAt ℝ
      (fun z : FinFourQuadraticPreparationParameter ↦ z.2.2) 0 := by
    exact finFourPreparationConstantCoeffCLM.analyticAt 0
  have hAy : AnalyticAt ℝ
      (fun y : FinFourQuadraticPreparationSource ↦ y.1.2.1) 0 := by
    exact (finFourPreparationLinearCoeffCLM ∘L
      finFourPreparationSourceParameterCLM).analyticAt 0
  have hBy : AnalyticAt ℝ
      (fun y : FinFourQuadraticPreparationSource ↦ y.1.2.2) 0 := by
    exact (finFourPreparationConstantCoeffCLM ∘L
      finFourPreparationSourceParameterCLM).analyticAt 0
  have hC : AnalyticAt ℝ C 0 := by
    simpa only [C] using
      analyticAt_scaledCompanionEndInput_comp
        analyticAt_finFourPreparationParameterPoint hA hB r
  have hD : AnalyticAt ℝ D 0 := by
    simpa only [D] using
      analyticAt_scaledDividedDifferenceEndInput_comp
        analyticAt_finFourPreparationPoint hAy hBy r r
  have hC0 : C 0 =
      scaledMonicQuadraticCompanionEndInput 0 0 0 r := by
    simp [C]
  have hD0 : D 0 =
      scaledMonicQuadraticDividedDifferenceEndInput 0 0 0 r r := by
    simp [D]
  have hfree2 := (freeLift (A := RealEnd 2) p).hasFPowerSeriesOnBall
    (freeLift_radius_pos (A := RealEnd 2) p hp.radius_pos)
  have hfree3 := (freeLift (A := RealEnd 3) p).hasFPowerSeriesOnBall
    (freeLift_radius_pos (A := RealEnd 3) p hp.radius_pos)
  have houter2 : AnalyticAt ℝ
      (freeLift (A := RealEnd 2) p).sum (C 0) := by
    apply hfree2.analyticAt_of_mem
    rw [hC0]
    exact hbase2
  have houter3 : AnalyticAt ℝ
      (freeLift (A := RealEnd 3) p).sum (D 0) := by
    apply hfree3.analyticAt_of_mem
    rw [hD0]
    exact hbase3
  have hsumC : AnalyticAt ℝ
      (fun z ↦ (freeLift (A := RealEnd 2) p).sum (C z)) 0 := by
    simpa only [Function.comp_def] using houter2.comp hC
  have hsumD : AnalyticAt ℝ
      (fun y ↦ (freeLift (A := RealEnd 3) p).sum (D y)) 0 := by
    simpa only [Function.comp_def] using houter3.comp hD
  have hq : AnalyticAt ℝ q 0 := by
    have he : AnalyticAt ℝ
        (fun y ↦ endEntryCLM 0 1
          ((freeLift (A := RealEnd 3) p).sum (D y))) 0 := by
      have ho := (endEntryCLM (n := 3) 0 1).analyticAt
        ((freeLift (A := RealEnd 3) p).sum (D 0))
      simpa only [Function.comp_def] using
        AnalyticAt.comp
          (f := fun y ↦ (freeLift (A := RealEnd 3) p).sum (D y))
          ho hsumD
    simpa only [q] using he.div_const
  have ht0 : AnalyticAt ℝ t0 0 := by
    have ho := (endEntryCLM (n := 2) 0 0).analyticAt
      ((freeLift (A := RealEnd 2) p).sum (C 0))
    simpa only [t0, Function.comp_def] using
      AnalyticAt.comp
        (f := fun z ↦ (freeLift (A := RealEnd 2) p).sum (C z))
        ho hsumC
  have ht1 : AnalyticAt ℝ t1 0 := by
    have he : AnalyticAt ℝ
        (fun z ↦ endEntryCLM 1 0
          ((freeLift (A := RealEnd 2) p).sum (C z))) 0 := by
      have ho := (endEntryCLM (n := 2) 1 0).analyticAt
        ((freeLift (A := RealEnd 2) p).sum (C 0))
      simpa only [Function.comp_def] using
        AnalyticAt.comp
          (f := fun z ↦ (freeLift (A := RealEnd 2) p).sum (C z))
          ho hsumC
    simpa only [t1] using he.div_const
  refine ⟨q, t0, t1, hq, ht0, ht1, ?_⟩
  have hsX : ∀ᶠ x : Fin 4 → ℝ in nhds 0,
      HasSum (fun n ↦ p n (fun _ ↦ x)) (t x) := by
    simpa only [zero_add] using hp.eventually_hasSum
  have hsX' : ∀ᶠ x : Fin 4 → ℝ in nhds (finFourPreparationPoint 0),
      HasSum (fun n ↦ p n (fun _ ↦ x)) (t x) := by
    simpa only [finFourPreparationPoint_zero] using hsX
  have hs :=
    analyticAt_finFourPreparationPoint.continuousAt.tendsto.eventually hsX'
  have hCmem : ∀ᶠ z : FinFourQuadraticPreparationParameter in nhds 0,
      C z ∈ Metric.eball 0
        (freeLift (A := RealEnd 2) p).radius := by
    have hopen : IsOpen (Metric.eball
        (0 : Fin 4 → RealEnd 2)
        (freeLift (A := RealEnd 2) p).radius) := Metric.isOpen_eball
    have hmem : C 0 ∈ Metric.eball 0
        (freeLift (A := RealEnd 2) p).radius := by
      rw [hC0]
      exact hbase2
    exact hC.continuousAt.tendsto.eventually (hopen.mem_nhds hmem)
  have hfst : Tendsto
      (fun y : FinFourQuadraticPreparationSource ↦ y.1)
      (nhds 0) (nhds 0) := by
    change ContinuousAt
      (Prod.fst : FinFourQuadraticPreparationSource →
        FinFourQuadraticPreparationParameter) 0
    exact continuousAt_fst
  have hCmemY := hfst.eventually hCmem
  have hDmem : ∀ᶠ y : FinFourQuadraticPreparationSource in nhds 0,
      D y ∈ Metric.eball 0
        (freeLift (A := RealEnd 3) p).radius := by
    have hopen : IsOpen (Metric.eball
        (0 : Fin 4 → RealEnd 3)
        (freeLift (A := RealEnd 3) p).radius) := Metric.isOpen_eball
    have hmem : D 0 ∈ Metric.eball 0
        (freeLift (A := RealEnd 3) p).radius := by
      rw [hD0]
      exact hbase3
    exact hD.continuousAt.tendsto.eventually (hopen.mem_nhds hmem)
  filter_upwards [hs, hCmemY, hDmem] with y hsy hcy hdy
  have hcompActual :
      scaledMonicQuadraticCompanionEndInput
          (finFourPreparationPoint y) y.1.2.1 y.1.2.2 r ∈
        Metric.eball 0 (freeLift (A := RealEnd 2) p).radius := by
    rw [scaledCompanionEndInput_eq_join_base]
    simpa only [C, finFourPreparationPoint, finFourBase_join] using hcy
  have hrel :=
    isScaledMonicQuadraticDividedDifference_freeLift_sum
      (p := p) (finFourPreparationPoint y) y.1.2.1 y.1.2.2
        r r hr hsy hcompActual hdy
  have hidentity := hrel.division_identity hr hr
  rw [scaledCompanionEndInput_eq_join_base] at hidentity
  simpa only [q, t0, t1, C, D, endEntryCLM_apply,
    finFourPreparationPoint, finFourJoin_apply_last,
    finFourBase_join] using hidentity

end

end ProofProject
