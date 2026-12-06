module

public import ProofProject.RestartFourCurrentParametricFullLogRemainder
public import ProofProject.RestartFourCurrentScalarLogCorrection
public import ProofProject.RestartFourActualLeadingHopfFamily

@[expose] public section


/-!
# A joint analytic extension of the current rescaled remainder

The physical weighted direction corresponding to a bounded logarithmic
state is generally nonzero at the critical equilibrium. The division
lemmas for the four named defects are therefore composed with that direction, including the moving spectral parameter. The result is one
seven-dimensional analytic remainder germ in `(q,z,t)`.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)
local notation "RestartFourScaleParameter" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)
local notation "RestartFourRescaledParameter" =>
  ((ℝ × RestartFourState) × ℝ)

set_option maxHeartbeats 5000000

/-- The unscaled physical core direction encoded by a logarithmic state. -/
def restartFourCurrentRescaledCoreDirection
    (z : RestartFourState) : RestartFourCoreDisplacement :=
  ![z 1, z 2, z 3, z 4]

/-- The unscaled positive external direction encoded by a logarithmic state at parameter `q`. -/
def restartFourCurrentRescaledExternalDirection
    (d : RestartFourAlgebraicData) (q : ℝ) (z : RestartFourState) :
    RestartFourExternalDisplacement :=
  ![d.amplitude q 0 * Real.exp (z 5),
    d.amplitude q 1 * Real.exp (z 6)]

/-- Translate `(q,z)` into the passive variables of the weighted analytic
division, retaining the entire unscaled direction. -/
def restartFourCurrentRescaledPassive
    (d : RestartFourAlgebraicData) (qz : ℝ × RestartFourState) :
    RestartFourScaleParameter :=
  ((qz.1 - d.qStar, qz.2 0 - d.alpha d.qStar),
    (restartFourCurrentRescaledCoreDirection qz.2,
      restartFourCurrentRescaledExternalDirection d qz.1 qz.2))

/-- Critical unscaled core direction of the logarithmic tube. -/
def restartFourCurrentRescaledBaseCoreDirection
    (d : RestartFourAlgebraicData) : RestartFourCoreDisplacement :=
  ![0,
    restartFourCriticalB d d.qStar 0,
    restartFourCriticalB d d.qStar 1,
    restartFourCriticalB d d.qStar 2]

/-- Critical unscaled external direction of the logarithmic tube. -/
def restartFourCurrentRescaledBaseExternalDirection
    (d : RestartFourAlgebraicData) : RestartFourExternalDisplacement :=
  d.amplitude d.qStar

@[simp] theorem restartFourCurrentRescaledPassive_base
    (d : RestartFourAlgebraicData) :
    restartFourCurrentRescaledPassive d
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      restartFourCurrentWeightedDirectionCenter
        (restartFourCurrentRescaledBaseCoreDirection d)
        (restartFourCurrentRescaledBaseExternalDirection d) := by
  apply Prod.ext
  · ext <;> simp [restartFourCurrentRescaledPassive,
      restartFourCurrentWeightedDirectionCenter,
      restartFourLeadingEquilibrium]
  · apply Prod.ext <;> funext i
    · fin_cases i <;>
        simp [restartFourCurrentRescaledPassive,
          restartFourCurrentWeightedDirectionCenter,
          restartFourCurrentRescaledCoreDirection,
          restartFourCurrentRescaledBaseCoreDirection,
          restartFourLeadingEquilibrium]
    · fin_cases i <;>
        simp [restartFourCurrentRescaledPassive,
          restartFourCurrentWeightedDirectionCenter,
          restartFourCurrentRescaledExternalDirection,
          restartFourCurrentRescaledBaseExternalDirection,
          restartFourLeadingEquilibrium]

/-- The passive-variable map is analytic at the critical logarithmic state. -/
theorem restartFourCurrentRescaledPassive_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentRescaledPassive d)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let p : ℝ × RestartFourState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hq : AnalyticAt ℝ (fun qz : ℝ × RestartFourState ↦ qz.1) p :=
    analyticAt_fst
  have hz (i : Fin 7) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ qz.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp analyticAt_snd
  have hqa : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ (qz.1, d.alpha d.qStar)) p :=
    hq.prod analyticAt_const
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦ d.amplitude qz.1 g) p := by
    simpa only [Function.comp_def] using
      ((restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
        ).amplitude g).comp_of_eq hqa rfl
  have he0 : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        d.amplitude qz.1 0 * Real.exp (qz.2 5)) p :=
    (hamp 0).mul (hz 5).rexp'
  have he1 : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        d.amplitude qz.1 1 * Real.exp (qz.2 6)) p :=
    (hamp 1).mul (hz 6).rexp'
  have hoffset : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        (qz.1 - d.qStar, qz.2 0 - d.alpha d.qStar)) p :=
    (hq.sub analyticAt_const).prod ((hz 0).sub analyticAt_const)
  have hx : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentRescaledCoreDirection qz.2) p := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa [restartFourCurrentRescaledCoreDirection] using hz 1
    · simpa [restartFourCurrentRescaledCoreDirection] using hz 2
    · simpa [restartFourCurrentRescaledCoreDirection] using hz 3
    · simpa [restartFourCurrentRescaledCoreDirection] using hz 4
  have heall : AnalyticAt ℝ
      (fun qz : ℝ × RestartFourState ↦
        restartFourCurrentRescaledExternalDirection d qz.1 qz.2) p := by
    apply AnalyticAt.pi
    intro g
    fin_cases g
    · simpa [restartFourCurrentRescaledExternalDirection] using he0
    · simpa [restartFourCurrentRescaledExternalDirection] using he1
  exact hoffset.prod (hx.prod heall)

/-- Compose the passive direction with the real scaling variable. -/
def restartFourCurrentRescaledWeightedInput
    (d : RestartFourAlgebraicData) (pt : RestartFourRescaledParameter) :
    RestartFourScaleParameter × ℝ :=
  (restartFourCurrentRescaledPassive d pt.1, pt.2)

/-- The rescaled logarithmic tube depends analytically on `(q,z,t)` at its
critical centre. -/
theorem restartFourCurrentRescaledWeightedInput_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentRescaledWeightedInput d)
      ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) := by
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  have hp : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦
        restartFourCurrentRescaledPassive d pt.1) base := by
    change AnalyticAt ℝ
      (restartFourCurrentRescaledPassive d ∘
        (Prod.fst : RestartFourRescaledParameter → ℝ × RestartFourState)) base
    exact (restartFourCurrentRescaledPassive_analyticAt hd).comp_of_eq
      analyticAt_fst rfl
  exact hp.prod (analyticAt_snd : AnalyticAt ℝ
    (fun pt : RestartFourRescaledParameter ↦ pt.2) base)

/-- The four leading normal/tangent terms retained in the two-restart expansion. -/
def restartFourCurrentRescaledRetainedCore
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : ℝ × RestartFourState) : Fin 4 → ℝ :=
  let leading := restartFourLeadingFamilyWithQuadratic d
    (restartFourCurrentActualBeta d hd)
    (restartFourCurrentActualQTwo d hd) qz
  ![leading 1 - qz.2 1,
    leading 2 - qz.2 2,
    leading 3 - qz.2 3,
    leading 4 - qz.2 4]

/-- Select the four normal/tangent coordinates from a seven-vector. -/
def restartFourCurrentRescaledCorePart
    (z : RestartFourState) : Fin 4 → ℝ :=
  ![z 1, z 2, z 3, z 4]

/-- Select the two logarithmic external coordinates from a seven-vector. -/
def restartFourCurrentRescaledExternalPart
    (z : RestartFourState) : Fin 2 → ℝ :=
  ![z 5, z 6]

/-- One analytic seven-vector extension of the exact rescaled
remainder. Its four coefficient functions are the recovery, core,
cancelled external-log, and scalar scale-correction quotients. -/
theorem exists_restartFourCurrentRescaledRemainder_analyticExtension
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∃ extension : RestartFourRescaledParameter → RestartFourState,
      AnalyticAt ℝ extension
          ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0) ∧
        ∀ᶠ pt in nhds
            ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0),
          restartFourCurrentPhysicalScaledRemainderA d hd
              (restartFourCurrentRescaledWeightedInput d pt) =
              pt.2 ^ 2 * extension pt 0 ∧
          (1 + pt.2) •
              restartFourCurrentPhysicalScaledRemainderCore d hd
                (restartFourCurrentRescaledWeightedInput d pt) =
            pt.2 ^ 3 •
              (restartFourCurrentRescaledCorePart (extension pt) -
                restartFourCurrentRescaledRetainedCore d hd pt.1) ∧
          (fun h ↦ restartFourScalarLogScaleCorrection pt.2 +
              restartFourCurrentPhysicalScaledFullLogMultiplierRemainder
                d hd h (restartFourCurrentRescaledWeightedInput d pt)) =
            pt.2 ^ 2 • restartFourCurrentRescaledExternalPart (extension pt) := by
  let x₀ := restartFourCurrentRescaledBaseCoreDirection d
  let e₀ := restartFourCurrentRescaledBaseExternalDirection d
  obtain ⟨coefficientA, hA, hAeq⟩ :=
    exists_restartFourCurrentPhysicalRemainderA_weightedCoefficient_at
      hd halphaInterior x₀ e₀
  obtain ⟨coefficientCore, hCore, hCoreEq⟩ :=
    exists_restartFourCurrentPhysicalRemainderCore_weightedCoefficient_at
      hd halphaInterior x₀ e₀
  obtain ⟨coefficientLog, hLog, hLogEq⟩ :=
    exists_restartFourCurrentPhysicalFullLogMultiplierRemainder_weightedCoefficient_at
      hd halphaInterior x₀ e₀
  obtain ⟨coefficientScale, hScale, hScaleEq⟩ :=
    exists_restartFourScalarLogScaleCorrection_coefficient
  let base : RestartFourRescaledParameter :=
    ((d.qStar, restartFourLeadingEquilibrium d d.qStar), 0)
  let weightedInput : RestartFourRescaledParameter →
      RestartFourScaleParameter × ℝ :=
    restartFourCurrentRescaledWeightedInput d
  have hweightedInput : AnalyticAt ℝ weightedInput base := by
    have hp : AnalyticAt ℝ
        (fun pt : RestartFourRescaledParameter ↦
          restartFourCurrentRescaledPassive d pt.1) base := by
      change AnalyticAt ℝ
        (restartFourCurrentRescaledPassive d ∘
          (Prod.fst : RestartFourRescaledParameter → ℝ × RestartFourState)) base
      exact (restartFourCurrentRescaledPassive_analyticAt hd).comp_of_eq
        analyticAt_fst rfl
    exact hp.prod (analyticAt_snd : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦ pt.2) base)
  have hweightedInputBase : weightedInput base =
      (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) := by
    dsimp [weightedInput, base, x₀, e₀,
      restartFourCurrentRescaledWeightedInput]
    rw [restartFourCurrentRescaledPassive_base]
  have hAc : AnalyticAt ℝ (coefficientA ∘ weightedInput) base :=
    hA.comp_of_eq hweightedInput hweightedInputBase
  have hCorec : AnalyticAt ℝ (coefficientCore ∘ weightedInput) base :=
    hCore.comp_of_eq hweightedInput hweightedInputBase
  have hLogc : AnalyticAt ℝ (coefficientLog ∘ weightedInput) base :=
    hLog.comp_of_eq hweightedInput hweightedInputBase
  have hScalec : AnalyticAt ℝ (coefficientScale ∘ Prod.snd) base := by
    exact hScale.comp_of_eq analyticAt_snd rfl
  let leading : ℝ × RestartFourState → RestartFourState :=
    restartFourLeadingFamilyWithQuadratic d
      (restartFourCurrentActualBeta d hd)
      (restartFourCurrentActualQTwo d hd)
  have hleading : AnalyticAt ℝ leading
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    exact restartFourLeadingFamilyWithQuadratic_analyticAt hd
      (restartFourCurrentActualBeta_analyticAt hd)
      (restartFourCurrentActualQTwo_analyticAt hd)
  have hleadingc : AnalyticAt ℝ (leading ∘ Prod.fst) base :=
    hleading.comp_of_eq
      (analyticAt_fst : AnalyticAt ℝ
        (Prod.fst : RestartFourRescaledParameter → ℝ × RestartFourState) base) rfl
  have hlead (i : Fin 7) : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦ leading pt.1 i) base := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hleadingc
  have hz (i : Fin 7) : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦ pt.1.2 i) base := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)
  have ht : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦ pt.2) base := analyticAt_snd
  have hAcoord : AnalyticAt ℝ
      (fun pt ↦ coefficientA (weightedInput pt)) base := by
    simpa only [Function.comp_def] using hAc
  have hCorecoord (i : Fin 4) : AnalyticAt ℝ
      (fun pt ↦ coefficientCore (weightedInput pt) i) base := by
    let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hCorec
  have hLogcoord (g : Fin 2) : AnalyticAt ℝ
      (fun pt ↦ coefficientLog (weightedInput pt) g) base := by
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (proj.analyticAt _).comp hLogc
  have hScaleCoord : AnalyticAt ℝ
      (fun pt : RestartFourRescaledParameter ↦ coefficientScale pt.2) base := by
    simpa only [Function.comp_def] using hScalec
  let extension : RestartFourRescaledParameter → RestartFourState :=
    fun pt ↦ ![
      coefficientA (weightedInput pt),
      leading pt.1 1 - pt.1.2 1 +
        (1 + pt.2) * coefficientCore (weightedInput pt) 0,
      leading pt.1 2 - pt.1.2 2 +
        (1 + pt.2) * coefficientCore (weightedInput pt) 1,
      leading pt.1 3 - pt.1.2 3 +
        (1 + pt.2) * coefficientCore (weightedInput pt) 2,
      leading pt.1 4 - pt.1.2 4 +
        (1 + pt.2) * coefficientCore (weightedInput pt) 3,
      coefficientScale pt.2 + coefficientLog (weightedInput pt) 0,
      coefficientScale pt.2 + coefficientLog (weightedInput pt) 1]
  refine ⟨extension, ?_, ?_⟩
  · apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact hAcoord
    · exact ((hlead 1).sub (hz 1)).add
        ((analyticAt_const.add ht).mul (hCorecoord 0))
    · exact ((hlead 2).sub (hz 2)).add
        ((analyticAt_const.add ht).mul (hCorecoord 1))
    · exact ((hlead 3).sub (hz 3)).add
        ((analyticAt_const.add ht).mul (hCorecoord 2))
    · exact ((hlead 4).sub (hz 4)).add
        ((analyticAt_const.add ht).mul (hCorecoord 3))
    · exact hScaleCoord.add (hLogcoord 0)
    · exact hScaleCoord.add (hLogcoord 1)
  · have hinputTendsto : Tendsto weightedInput (nhds base)
        (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)) := by
      rw [← hweightedInputBase]
      exact hweightedInput.continuousAt
    have htTendsto : Tendsto (fun pt : RestartFourRescaledParameter ↦ pt.2)
        (nhds base) (nhds 0) := by
      exact (analyticAt_snd : AnalyticAt ℝ
        (fun pt : RestartFourRescaledParameter ↦ pt.2) base).continuousAt
    filter_upwards [hinputTendsto.eventually hAeq,
      hinputTendsto.eventually hCoreEq,
      hinputTendsto.eventually hLogEq,
      htTendsto.eventually hScaleEq] with pt hApt hCorept hLogpt hScalept
    refine ⟨?_, ?_, ?_⟩
    · simpa [extension, weightedInput,
        restartFourCurrentRescaledWeightedInput] using hApt
    · funext i
      have hi := congrFun hCorept i
      fin_cases i <;>
        simp [extension, weightedInput,
          restartFourCurrentRescaledWeightedInput,
          restartFourCurrentRescaledCorePart,
          restartFourCurrentRescaledRetainedCore,
          leading, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;>
        rw [hi] <;> ring
    · funext g
      fin_cases g
      · have hg := hLogpt 0
        simp [extension, weightedInput,
          restartFourCurrentRescaledWeightedInput,
          restartFourCurrentRescaledExternalPart,
          Pi.smul_apply, smul_eq_mul, hScalept] at hg ⊢
        linarith
      · have hg := hLogpt 1
        simp [extension, weightedInput,
          restartFourCurrentRescaledWeightedInput,
          restartFourCurrentRescaledExternalPart,
          Pi.smul_apply, smul_eq_mul, hScalept] at hg ⊢
        linarith

end

end ProofProject
