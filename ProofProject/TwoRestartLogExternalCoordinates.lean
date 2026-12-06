module

public import ProofProject.TwoRestartCurrentScalarCoordinates
public import ProofProject.SpectralCriticalOrientation

@[expose] public section


/-!
# Logarithmic external coordinates for arbitrary-restart two-restart expansion

The Hopf field uses logarithmic external amplitudes. Physical weights are
`amplitude(q,g) * exp(phi_g)`, and scales them by `n⁻²`.

The `B` block is scaled about the moving fixed sheet
`source.germ.criticalB q`, exactly as in source; it is not scaled about
the zero vector.
-/

namespace ProofProject

noncomputable section

/-- Replace the two logarithmic external coordinates by physical masses. -/
def twoRestartLogExternalToPhysical
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two
    (scalarHopfStateA z) (scalarHopfStateU z) (scalarHopfStateB z)
    (fun g ↦ source.germ.amplitude q g * Real.exp (scalarHopfStatePhi z g))

/-- Replace positive physical external masses by logarithmic amplitudes. -/
def twoRestartPhysicalExternalToLog
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two
    (scalarHopfStateA z) (scalarHopfStateU z) (scalarHopfStateB z)
    (fun g ↦ Real.log (scalarHopfStatePhi z g /
      source.germ.amplitude q g))

/-- Physical-to-log is a left inverse when the two reference amplitudes are
positive. -/
@[simp] theorem twoRestartPhysicalExternalToLog_logExternalToPhysical
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    (z : Fin (r + 3) → ℝ) :
    twoRestartPhysicalExternalToLog source q
        (twoRestartLogExternalToPhysical source q z) = z := by
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical]
  · simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical]
  · simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical]
  · funext g
    have hne := (hamp g).ne'
    simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical, hne]

/-- Log-to-physical is a left inverse on positive physical masses. -/
@[simp] theorem twoRestartLogExternalToPhysical_physicalExternalToLog
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hamp : ∀ g : Fin 2, 0 < source.germ.amplitude q g)
    {z : Fin (r + 3) → ℝ}
    (hext : ∀ g : Fin 2, 0 < scalarHopfStatePhi z g) :
    twoRestartLogExternalToPhysical source q
        (twoRestartPhysicalExternalToLog source q z) = z := by
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical]
  · simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical]
  · simp [twoRestartPhysicalExternalToLog,
      twoRestartLogExternalToPhysical]
  · funext g
    have hratio : 0 < scalarHopfStatePhi z g /
        source.germ.amplitude q g := div_pos (hext g) (hamp g)
    simp only [twoRestartLogExternalToPhysical,
      twoRestartPhysicalExternalToLog,
      scalarHopfStatePhi_stateJoin, Real.exp_log hratio]
    field_simp [(hamp g).ne']

/-- The logarithmic scaling in scalar coordinates. -/
def twoRestartLogScaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (n : ℕ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two (scalarHopfStateA z)
    ((n : ℝ)⁻¹ * scalarHopfStateU z)
    (fun j ↦ source.germ.criticalB q j +
      (n : ℝ)⁻¹ * scalarHopfStateB z j)
    (fun g ↦ scalarHopfStatePhi z g - 2 * Real.log (n : ℝ))

/-- The inverse logarithmic scaling for a positive tail index. -/
def twoRestartLogUnscaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (n : ℕ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two (scalarHopfStateA z)
    ((n : ℝ) * scalarHopfStateU z)
    (fun j ↦ (n : ℝ) *
      (scalarHopfStateB z j - source.germ.criticalB q j))
    (fun g ↦ scalarHopfStatePhi z g + 2 * Real.log (n : ℝ))

@[simp] theorem twoRestartLogUnscaleState_scaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : Fin (r + 3) → ℝ) :
    twoRestartLogUnscaleState source q n
      (twoRestartLogScaleState source q n z) = z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartLogUnscaleState, twoRestartLogScaleState]
  · simp [twoRestartLogUnscaleState, twoRestartLogScaleState,
      hn0]
  · funext j
    simp [twoRestartLogUnscaleState, twoRestartLogScaleState,
      hn0]
  · funext g
    simp [twoRestartLogUnscaleState, twoRestartLogScaleState]

@[simp] theorem twoRestartLogScaleState_unscaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : Fin (r + 3) → ℝ) :
    twoRestartLogScaleState source q n
      (twoRestartLogUnscaleState source q n z) = z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartLogUnscaleState, twoRestartLogScaleState]
  · simp [twoRestartLogUnscaleState, twoRestartLogScaleState,
      hn0]
  · funext j
    simp [twoRestartLogUnscaleState, twoRestartLogScaleState,
      hn0]
  · funext g
    simp [twoRestartLogUnscaleState, twoRestartLogScaleState]

/-- Physical form of the same scaling. -/
def twoRestartPhysicalScaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (n : ℕ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two (scalarHopfStateA z)
    ((n : ℝ)⁻¹ * scalarHopfStateU z)
    (fun j ↦ source.germ.criticalB q j +
      (n : ℝ)⁻¹ * scalarHopfStateB z j)
    (fun g ↦ (n : ℝ)⁻¹ ^ 2 * source.germ.amplitude q g *
      Real.exp (scalarHopfStatePhi z g))

/-- Logarithmic scaling followed by physical realization is precisely the
weighted physical scaling. -/
theorem twoRestartLogExternalToPhysical_logScaleState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : Fin (r + 3) → ℝ) :
    twoRestartLogExternalToPhysical source q
        (twoRestartLogScaleState source q n z) =
      twoRestartPhysicalScaleState source q n z := by
  have hnpos : 0 < (n : ℝ) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hexp (x : ℝ) :
      Real.exp (x - 2 * Real.log (n : ℝ)) =
        (n : ℝ)⁻¹ ^ 2 * Real.exp x := by
    rw [Real.exp_sub]
    rw [show 2 * Real.log (n : ℝ) =
      Real.log (n : ℝ) + Real.log (n : ℝ) by ring,
      Real.exp_add, Real.exp_log hnpos]
    field_simp [hn0]
  apply scalarHopfState_ext source.restart_ge_two
  · simp [twoRestartLogExternalToPhysical,
      twoRestartLogScaleState, twoRestartPhysicalScaleState]
  · simp [twoRestartLogExternalToPhysical,
      twoRestartLogScaleState, twoRestartPhysicalScaleState]
  · simp [twoRestartLogExternalToPhysical,
      twoRestartLogScaleState, twoRestartPhysicalScaleState]
  · funext g
    simp [twoRestartLogExternalToPhysical,
      twoRestartLogScaleState, twoRestartPhysicalScaleState,
      hexp]
    ring

/-- Physical realization of logarithmic external coordinates is jointly
analytic at the retained parameter and scalar equilibrium. -/
theorem twoRestartLogExternalToPhysical_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        twoRestartLogExternalToPhysical source qz.1 qz.2)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  let p : ℝ × (Fin (r + 3) → ℝ) :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) p := analyticAt_fst
  have hcoord (i : Fin (r + 3)) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.2 i) p := by
    let proj : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have ha : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStateA qz.2) p := by
    simpa [scalarHopfStateA] using hcoord (0 : Fin (r + 3))
  have hu : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStateU qz.2) p := by
    simpa [scalarHopfStateU] using hcoord (1 : Fin (r + 3))
  have hB : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStateB qz.2) p := by
    apply AnalyticAt.pi
    intro j
    simpa [scalarHopfStateB] using
      hcoord ⟨(j : ℕ) + 2, by omega⟩
  have hphi (g : Fin 2) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ scalarHopfStatePhi qz.2 g) p := by
    simpa [scalarHopfStatePhi] using
      hcoord ⟨r + 1 + (g : ℕ), by omega⟩
  have hamp (g : Fin 2) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        source.germ.amplitude qz.1 g) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.amplitude q g) ∘
        fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) p
    exact (source.amplitude_analyticAt g).comp
      (f := fun qz : ℝ × (Fin (r + 3) → ℝ) ↦ qz.1) hq
  have hext : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        fun g ↦ source.germ.amplitude qz.1 g *
          Real.exp (scalarHopfStatePhi qz.2 g)) p := by
    apply AnalyticAt.pi
    intro g
    exact (hamp g).mul (hphi g).rexp'
  have hblocks : AnalyticAt ℝ
      (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        (((scalarHopfStateA qz.2, scalarHopfStateU qz.2),
          (scalarHopfStateB qz.2,
            fun g ↦ source.germ.amplitude qz.1 g *
              Real.exp (scalarHopfStatePhi qz.2 g))))) p :=
    (ha.prod hu).prod (hB.prod hext)
  change AnalyticAt ℝ
    ((scalarHopfStateJoinCLM source.restart_ge_two) ∘
      fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
        (((scalarHopfStateA qz.2, scalarHopfStateU qz.2),
          (scalarHopfStateB qz.2,
            fun g ↦ source.germ.amplitude qz.1 g *
              Real.exp (scalarHopfStatePhi qz.2 g))))) p
  exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp
    hblocks

end

end ProofProject
