module

public import ProofProject.TwoRestartFactorCoordinateMap
public import ProofProject.SpectralAnalyticPolynomialFamilies
public import ProofProject.FiniteNodalPolynomialAnalyticity

@[expose] public section


/-!
# Translation between scalar and raw factor coordinates

The nonlinear factor chart naturally uses `(a,U,C,H_0,…,H_{r-3})`, while
the retained Hopf field uses `(a,u,B,phi)`. This module gives the moving
affine translation between those conventions at arbitrary restart length.
-/

namespace ProofProject

noncomputable section

/-- Raw factor coordinates corresponding to a scalar Hopf state.  At the
moving equilibrium this is exactly `(a,0,C₀,H_q)`. -/
def twoRestartCurrentScalarToRawPhase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    TwoRestartPhaseFactorState r :=
  let a := scalarHopfStateA z
  let base := (twoRestartPhaseIntrinsicBase source q a).2
  let normal := twoRestartNormalVector source.restart_ge_two z
  let critical := twoRestartNormalVector source.restart_ge_two
    (source.germ.equilibrium source.restart_ge_two q)
  (a, fun j ↦ base j + normal j - critical j)

/-- Convert raw factor coordinates and two physical external entries back
to the scalar Hopf convention. -/
def twoRestartCurrentRawPhaseToScalar
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (y : TwoRestartPhaseFactorState r)
    (external : Fin 2 → ℝ) : Fin (r + 3) → ℝ :=
  let base := (twoRestartPhaseIntrinsicBase source q y.1).2
  let critical := twoRestartNormalVector source.restart_ge_two
    (source.germ.equilibrium source.restart_ge_two q)
  let normal : Fin r → ℝ := fun j ↦ y.2 j - base j + critical j
  scalarHopfStateJoin source.restart_ge_two y.1
    (normal (twoRestartNormalUIndex source.restart_ge_two))
    (fun j ↦ normal
      (twoRestartNormalBIndex source.restart_ge_two j)) external

@[simp] theorem twoRestartCurrentRawPhaseToScalar_a
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (y : TwoRestartPhaseFactorState r)
    (external : Fin 2 → ℝ) :
    scalarHopfStateA
        (twoRestartCurrentRawPhaseToScalar source q y external) = y.1 := by
  simp [twoRestartCurrentRawPhaseToScalar]

@[simp] theorem twoRestartCurrentRawPhaseToScalar_normal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (y : TwoRestartPhaseFactorState r)
    (external : Fin 2 → ℝ) :
    twoRestartNormalVector source.restart_ge_two
        (twoRestartCurrentRawPhaseToScalar source q y external) =
      fun j ↦ y.2 j -
        (twoRestartPhaseIntrinsicBase source q y.1).2 j +
        twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two q) j := by
  simpa only [twoRestartCurrentRawPhaseToScalar] using
    (twoRestartNormalVector_stateJoin_of_normal
      source.restart_ge_two y.1
      (fun j ↦ y.2 j -
        (twoRestartPhaseIntrinsicBase source q y.1).2 j +
        twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two q) j)
      external)

@[simp] theorem twoRestartCurrentRawPhaseToScalar_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (y : TwoRestartPhaseFactorState r)
    (external : Fin 2 → ℝ) :
    scalarHopfStatePhi
        (twoRestartCurrentRawPhaseToScalar source q y external) =
      external := by
  simp [twoRestartCurrentRawPhaseToScalar]

/-- Scalar-to-raw followed by raw-to-scalar is the identity. -/
@[simp] theorem twoRestartCurrentRawPhaseToScalar_scalarToRawPhase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) :
    twoRestartCurrentRawPhaseToScalar source q
        (twoRestartCurrentScalarToRawPhase source q z)
        (scalarHopfStatePhi z) = z := by
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartCurrentScalarToRawPhase]
  · rw [← twoRestartNormalVector_zero source.restart_ge_two]
    rw [twoRestartCurrentRawPhaseToScalar_normal]
    simp only [twoRestartCurrentScalarToRawPhase]
    ring_nf
    exact twoRestartNormalVector_zero source.restart_ge_two z
  · funext j
    rw [← twoRestartNormalVector_succ source.restart_ge_two]
    rw [twoRestartCurrentRawPhaseToScalar_normal]
    simp only [twoRestartCurrentScalarToRawPhase]
    ring_nf
    exact twoRestartNormalVector_succ source.restart_ge_two z j
  · exact twoRestartCurrentRawPhaseToScalar_external source q
      (twoRestartCurrentScalarToRawPhase source q z)
      (scalarHopfStatePhi z)

/-- Raw-to-scalar followed by scalar-to-raw recovers the raw phase state. -/
@[simp] theorem twoRestartCurrentScalarToRawPhase_rawPhaseToScalar
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (y : TwoRestartPhaseFactorState r)
    (external : Fin 2 → ℝ) :
    twoRestartCurrentScalarToRawPhase source q
        (twoRestartCurrentRawPhaseToScalar source q y external) = y := by
  apply Prod.ext
  · simp [twoRestartCurrentScalarToRawPhase]
  · funext j
    simp only [twoRestartCurrentScalarToRawPhase,
      twoRestartCurrentRawPhaseToScalar_a]
    rw [congrFun (twoRestartCurrentRawPhaseToScalar_normal
      source q y external) j]
    ring

/-- The moving scalar equilibrium is sent to the exact raw fixed-sheet
factor base. -/
theorem twoRestartCurrentScalarToRawPhase_equilibrium
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) :
    twoRestartCurrentScalarToRawPhase source q
        (source.germ.equilibrium source.restart_ge_two q) =
      twoRestartPhaseIntrinsicBase source q
        (source.germ.recovery q) := by
  apply Prod.ext
  · change source.germ.recovery q = source.germ.recovery q
    rfl
  · funext j
    simp [twoRestartCurrentScalarToRawPhase,
      ScalarHopfLeadingGerm.equilibrium]

set_option maxHeartbeats 800000 in
/-- The moving scalar-to-raw translation is jointly analytic at the retained
parameter and equilibrium. -/
theorem twoRestartCurrentScalarToRawPhase_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        twoRestartCurrentScalarToRawPhase source qz.1 qz.2)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  let p : ℝ × (Fin (r + 3) → ℝ) :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) p := analyticAt_fst
  have hz : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.2) p := analyticAt_snd
  have ha : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStateA qz.2) p := by
    let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  let normalLM :
      (Fin (r + 3) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := twoRestartNormalVector source.restart_ge_two
      map_add' := by
        intro x y
        funext j
        let k : Fin (1 + (r - 1)) := Fin.cast (by
          have := source.restart_ge_two
          omega) j
        change (Fin.append ![scalarHopfStateU (x + y)]
            (scalarHopfStateB (x + y))) k =
          (Fin.append ![scalarHopfStateU x] (scalarHopfStateB x)) k +
            (Fin.append ![scalarHopfStateU y] (scalarHopfStateB y)) k
        refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) k
        · fin_cases i
          simp [scalarHopfStateU]
        · simp [scalarHopfStateB]
      map_smul' := by
        intro c x
        funext j
        let k : Fin (1 + (r - 1)) := Fin.cast (by
          have := source.restart_ge_two
          omega) j
        change (Fin.append ![scalarHopfStateU (c • x)]
            (scalarHopfStateB (c • x))) k =
          c * (Fin.append ![scalarHopfStateU x] (scalarHopfStateB x)) k
        refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) k
        · fin_cases i
          simp [scalarHopfStateU]
        · simp [scalarHopfStateB] }
  let normalCLM :
      (Fin (r + 3) → ℝ) →L[ℝ] (Fin r → ℝ) :=
    normalLM.toContinuousLinearMap
  have hnormal : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        twoRestartNormalVector source.restart_ge_two qz.2) p := by
    change AnalyticAt ℝ (normalCLM ∘ Prod.snd) p
    exact (normalCLM.analyticAt _).comp analyticAt_snd
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hcritical : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two qz.1)) p := by
    have heqComp : AnalyticAt ℝ
        (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
          source.germ.equilibrium source.restart_ge_two qz.1) p := by
      change AnalyticAt ℝ
        ((source.germ.equilibrium source.restart_ge_two) ∘
          fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) p
      exact hequilibrium.comp
        (f := fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) hq
    change AnalyticAt ℝ
      (normalCLM ∘ fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        source.germ.equilibrium source.restart_ge_two qz.1) p
    exact (normalCLM.analyticAt _).comp heqComp
  have hbase : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        (twoRestartPhaseIntrinsicBase source qz.1
          (scalarHopfStateA qz.2)).2) p := by
    apply AnalyticAt.pi
    intro j
    simp only [twoRestartPhaseIntrinsicBase]
    split_ifs with hzero hone
    · exact analyticAt_const
    · exact analyticAt_const
    · change AnalyticAt ℝ
        (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
          (∏ i : Fin (r - 2),
            (Polynomial.X - Polynomial.C (source.removedRoot qz.1 i))).coeff
              (j.1 - 2)) p
      change AnalyticAt ℝ
        ((fun q ↦ (∏ i : Fin (r - 2),
          (Polynomial.X - Polynomial.C (source.removedRoot q i))).coeff
            (j.1 - 2)) ∘
          fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) p
      exact (analyticAt_coeff_prod_X_sub_C
        (fun i ↦ source.removedRoot_analyticAt i) (j.1 - 2)).comp
          (f := fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) hq
  apply ha.prod
  exact (hbase.add hnormal).sub hcritical

end

end ProofProject
