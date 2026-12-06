module

public import ProofProject.TwoRestartGeneralPhysicalNormalColumn
public import ProofProject.AnalyticDistinguishedColumnCubic
public import ProofProject.TwoRestartQuadraticJetRealization

@[expose] public section


/-!
# Parameter-uniform core cubic jet for the return

The weighted scaling treats `(U,B-Bcrit(q))` as the degree-one physical
variables. This module gives those variables at arbitrary restart
length and transports the exact fixed-sheet and normal-column identities
of the nonlinear factor chart to the physical return.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))

/-- The distinguished `U` basis in the weighted core displacement. -/
def twoRestartCurrentCoreNormalBasis
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    CoreDisplacement r :=
  Pi.single ⟨0, by have hr := source.restart_ge_four; omega⟩ 1

/-- Insert `(U,B-Bcrit(q))` above the moving physical fixed sheet. -/
def twoRestartCurrentParametricCoreState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) (x : CoreDisplacement r) : State r :=
  scalarHopfStateJoin source.restart_ge_two qa.2
    (x ⟨0, by have hr := source.restart_ge_four; omega⟩)
    (fun j ↦ source.germ.criticalB qa.1 j +
      x ⟨(j : ℕ) + 1, by have hr := source.restart_ge_four; omega⟩) 0

@[simp] theorem twoRestartCurrentParametricCoreState_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) :
    twoRestartCurrentParametricCoreState source qa 0 =
      twoRestartCurrentFixedSheetState source qa.1 qa.2 := by
  apply scalarHopfState_ext source.restart_ge_two <;>
    simp [twoRestartCurrentParametricCoreState,
      twoRestartCurrentFixedSheetState]

/-- The current physical return restricted to a moving core fibre. -/
def twoRestartCurrentParametricCoreReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (qa : ℝ × ℝ) (x : CoreDisplacement r) : State r :=
  twoRestartCurrentIntrinsicPhysicalReturn source hcoprime qa.1
    (twoRestartCurrentParametricCoreState source qa x)

/-- Remove the identity from the `U,B` part of the core return. -/
def twoRestartCurrentParametricCoreIncrement
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (qa : ℝ × ℝ) (x : CoreDisplacement r) : CoreDisplacement r :=
  twoRestartNormalVector source.restart_ge_two
      (twoRestartCurrentParametricCoreReturn source hcoprime qa x) -
    twoRestartNormalVector source.restart_ge_two
      (twoRestartCurrentParametricCoreState source qa x)

/-- The packed `U,B` selector as a continuous linear map. -/
def twoRestartNormalVectorCLM
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    State r →L[ℝ] CoreDisplacement r :=
  LinearMap.toContinuousLinearMap
    { toFun := twoRestartNormalVector source.restart_ge_two
      map_add' := by
        intro x y
        funext j
        have hr := source.restart_ge_four
        unfold twoRestartNormalVector
        let k : Fin (1 + (r - 1)) := Fin.cast (by omega) j
        change Fin.append ![x 1 + y 1]
            (scalarHopfStateB (x + y)) k =
          Fin.append ![x 1] (scalarHopfStateB x) k +
            Fin.append ![y 1] (scalarHopfStateB y) k
        refine Fin.addCases ?_ ?_ k
        · intro i
          fin_cases i
          simp
        · intro i
          simp [scalarHopfStateB]
      map_smul' := by
        intro s x
        funext j
        have hr := source.restart_ge_four
        unfold twoRestartNormalVector
        let k : Fin (1 + (r - 1)) := Fin.cast (by omega) j
        change Fin.append ![s * x 1]
            (scalarHopfStateB (s • x)) k =
          s * Fin.append ![x 1] (scalarHopfStateB x) k
        refine Fin.addCases ?_ ?_ k
        · intro i
          fin_cases i
          simp
        · intro i
          simp [scalarHopfStateB] }

@[simp] theorem twoRestartNormalVectorCLM_apply
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : State r) :
    twoRestartNormalVectorCLM source z =
      twoRestartNormalVector source.restart_ge_two z := rfl

/-- The moving core-state insertion is jointly analytic at the retained
parameter, recovery root, and zero displacement. -/
theorem twoRestartCurrentParametricCoreJointState_analyticAt
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        (qax.1.1,
          twoRestartCurrentParametricCoreState
            configuration.source qax.1 qax.2))
      ((configuration.source.parameter,
        configuration.source.germ.recovery configuration.source.parameter),
        0) := by
  let source := configuration.source
  let p : (ℝ × ℝ) × CoreDisplacement r :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  have hqa : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1) p :=
    analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) p :=
    analyticAt_fst.comp hqa
  have ha : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.2) p :=
    analyticAt_snd.comp hqa
  have hx (j : Fin r) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.2 j) p := by
    let proj : CoreDisplacement r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hcritical (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        source.germ.criticalB qax.1.1 j) p := by
    let proj : State r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) ⟨(j : ℕ) + 2, by omega⟩
    have hequilibriumComp : AnalyticAt ℝ
        (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
          source.germ.equilibrium source.restart_ge_two qax.1.1) p :=
      by
        change AnalyticAt ℝ
          ((source.germ.equilibrium source.restart_ge_two) ∘
            fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) p
        exact hequilibrium.comp
          (f := fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) hq
    have hcoord : AnalyticAt ℝ
        (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
          scalarHopfStateB
            (source.germ.equilibrium source.restart_ge_two qax.1.1) j) p := by
      change AnalyticAt ℝ
        (proj ∘ fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
          source.germ.equilibrium source.restart_ge_two qax.1.1) p
      exact (proj.analyticAt _).comp hequilibriumComp
    simpa [ScalarHopfLeadingGerm.equilibrium] using hcoord
  have hnormal : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        qax.2 ⟨0, by have hr := source.restart_ge_four; omega⟩) p :=
    hx ⟨0, by have hr := source.restart_ge_four; omega⟩
  have hB : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        fun j : Fin (r - 1) ↦ source.germ.criticalB qax.1.1 j +
          qax.2 ⟨(j : ℕ) + 1,
            by have hr := source.restart_ge_four; omega⟩) p := by
    apply AnalyticAt.pi
    intro j
    exact (hcritical j).add
      (hx ⟨(j : ℕ) + 1, by have hr := source.restart_ge_four; omega⟩)
  have hblocks : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        ((qax.1.2,
          qax.2 ⟨0, by have hr := source.restart_ge_four; omega⟩),
          ((fun j : Fin (r - 1) ↦ source.germ.criticalB qax.1.1 j +
            qax.2 ⟨(j : ℕ) + 1,
              by have hr := source.restart_ge_four; omega⟩),
            (0 : Fin 2 → ℝ)))) p :=
    (ha.prod hnormal).prod (hB.prod analyticAt_const)
  have hstate : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        twoRestartCurrentParametricCoreState source qax.1 qax.2) p := by
    change AnalyticAt ℝ
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
        fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
          ((qax.1.2,
            qax.2 ⟨0, by have hr := source.restart_ge_four; omega⟩),
            ((fun j : Fin (r - 1) ↦ source.germ.criticalB qax.1.1 j +
              qax.2 ⟨(j : ℕ) + 1,
                by have hr := source.restart_ge_four; omega⟩), 0))) p
    exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
      hblocks
  exact hq.prod hstate

@[simp] theorem twoRestartCurrentParametricCoreJointState_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    (configuration.source.parameter,
      twoRestartCurrentParametricCoreState configuration.source
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter) 0) =
      (configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter) := by
  apply Prod.ext
  · rfl
  · rw [twoRestartCurrentParametricCoreState_zero]
    rfl

/-- The moving core increment is jointly analytic at the retained sheet. -/
theorem twoRestartCurrentParametricCoreIncrement_joint_analyticAt
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
        twoRestartCurrentParametricCoreIncrement configuration.source
          configuration.phase_coprime qax.1 qax.2)
      ((configuration.source.parameter,
        configuration.source.germ.recovery configuration.source.parameter),
        0) := by
  let source := configuration.source
  let p : (ℝ × ℝ) × CoreDisplacement r :=
    ((source.parameter, source.germ.recovery source.parameter), 0)
  let state := fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
    (qax.1.1,
      twoRestartCurrentParametricCoreState source qax.1 qax.2)
  have hstate : AnalyticAt ℝ state p := by
    simpa only [state, source, p] using
      twoRestartCurrentParametricCoreJointState_analyticAt configuration
  have hstateBase : state p =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    simpa only [state, source, p] using
      twoRestartCurrentParametricCoreJointState_base configuration
  have hreturn : AnalyticAt ℝ
      ((twoRestartCurrentIntrinsicPhysicalJointReturn source
        configuration.phase_coprime) ∘ state) p :=
    (twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
      configuration).comp_of_eq hstate hstateBase
  change AnalyticAt ℝ
    (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
      twoRestartNormalVectorCLM source
        ((twoRestartCurrentIntrinsicPhysicalJointReturn source
          configuration.phase_coprime) (state qax)) -
      twoRestartNormalVectorCLM source (state qax).2) p
  exact (((twoRestartNormalVectorCLM source).analyticAt _).comp
      hreturn).sub
    (((twoRestartNormalVectorCLM source).analyticAt _).comp
      (analyticAt_snd.comp hstate))

/-- On the regular nonlinear-chart locus, zero intrinsic normal coordinate
is an exact fixed sheet of the two-block physical return. -/
theorem twoRestartCurrentIntrinsicPhysicalReturn_eq_of_regular_zeroNormal
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {z : State r}
    (hphi : scalarHopfStatePhi z = 0)
    (htarget :
      (q, twoRestartCurrentScalarToRawPhase source q z) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).target)
    (hregular : TwoRestartPhaseTwoStepRegularData source q
      (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)))
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q)
      (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)).1
      (generalMonicPolynomial r
        (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
          (twoRestartCurrentScalarToRawPhase source q z)).2)
      (twoRestartPhasePartnerPolynomial source q
        (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
          (twoRestartCurrentScalarToRawPhase source q z)).1
        (generalMonicPolynomial r
          (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
            (twoRestartCurrentScalarToRawPhase source q z)).2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠
      (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartCurrentScalarToRawPhase source q z)).1) :
    twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q z = z := by
  let y := twoRestartCurrentScalarToRawPhase source q z
  let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q y
  let e := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
  have hright : twoRestartPhaseCoordinateMap source q c = y := by
    exact twoRestartCurrentPhaseCoordinateInverse_right_inv
      source hcoprime htarget
  have hparameter : (e.symm (q, y)).1 = q :=
    twoRestartPhaseCoordinateJointHomeomorph_symm_parameter
      source hcoprime htarget
  have hsource : (q, c) ∈ e.source := by
    have hmapped : e.symm (q, y) ∈ e.source := e.map_target htarget
    have heq : e.symm (q, y) = (q, c) := by
      apply Prod.ext
      · exact hparameter
      · rfl
    rwa [heq] at hmapped
  have hfixed : twoRestartPhaseWeightToCoefficientChart source q
      (twoRestartPhaseMonicTwoBlockReturn source q c) = c := by
    exact hregular.decodedMonicTwoBlockReturn_eq hU hroot_ne
  have hz : twoRestartCurrentRawPhaseToScalar source q y 0 = z := by
    rw [← hphi]
    exact twoRestartCurrentRawPhaseToScalar_scalarToRawPhase source q z
  calc
    twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q z =
        twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q
          (twoRestartCurrentRawPhaseToScalar source q
            (twoRestartPhaseCoordinateMap source q c) 0) := by
          rw [hright, hz]
    _ = twoRestartCurrentRawPhaseToScalar source q
          (twoRestartPhaseCoordinateMap source q
            (twoRestartPhaseWeightToCoefficientChart source q
              (twoRestartPhaseMonicTwoBlockReturn source q c))) 0 :=
          twoRestartCurrentIntrinsicPhysicalReturn_rawPhase_zeroExternal
            source hcoprime hsource hregular
    _ = z := by rw [hfixed, hright, hz]

end

end ProofProject
