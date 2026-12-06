module

public import ProofProject.SpectralNormalizedElevationGeometry
public import ProofProject.OneStepParametricPhaseWeightJets
public import ProofProject.OneStepScalarPhasePositivity

@[expose] public section


/-!
# Generic regularized kernel weights for elevation

This is the arbitrary-restart version of the weight layer in the degree elevation.
The inverse distant-node scale is `epsilon`. The old core weights extend
analytically across `epsilon = 0`; the new right-core weights have the exact
orders `epsilon^(2*r-1)` in the `P` phase and `epsilon` in the `Q` phase.

These formulas describe the two phase weights in the parametric construction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 2000000

/-! ## The continued old weights -/

def spectralParametricContinuedPhaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  oneStepParametricContinuedPhaseWeight
    (parameterizedPolynomialEval source.Q)
    (spectralParametricCoreRoot source) i qae

def spectralParametricContinuedPhaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  oneStepParametricContinuedPhaseWeight
    (parameterizedPolynomialEval source.P)
    (spectralParametricCoreRoot source) i qae

theorem spectralParametricContinuedPhaseWeightP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (spectralParametricContinuedPhaseWeightP source i)
      ((source.parameter, a), 0) := by
  apply oneStepParametricContinuedPhaseWeight_analyticAt i
    (spectralParametricCoreRoot_analyticAt source)
    (spectralParametricCoreRoot_base source)
    (source.coreRoot_injective_on source.parameter source.parameter_mem)
  exact source.evalQ_analyticAt _

theorem spectralParametricContinuedPhaseWeightQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (spectralParametricContinuedPhaseWeightQ source i)
      ((source.parameter, a), 0) := by
  apply oneStepParametricContinuedPhaseWeight_analyticAt i
    (spectralParametricCoreRoot_analyticAt source)
    (spectralParametricCoreRoot_base source)
    (source.coreRoot_injective_on source.parameter source.parameter_mem)
  exact source.evalP_analyticAt _

@[simp] theorem spectralParametricContinuedPhaseWeightP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    spectralParametricContinuedPhaseWeightP source i
        ((source.parameter, a), 0) =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot
        source.parameter a i := by
  rw [spectralParametricContinuedPhaseWeightP,
    oneStepParametricContinuedPhaseWeight_base _ _ _ _ _
      (spectralParametricCoreRoot_base source)]
  have hphase :
      source.scalarFactorAtParameter.phaseWeightP source.restart_ge_two a i =
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot
          source.parameter a i := by
    simp only [ScalarEqualityFactorConfiguration.phaseWeightP,
      scalarHopfPhaseWeightP]
    rw [source.scalarFactor_coreRoot, source.scalarFactor_delta]
    rfl
  rw [← hphase]
  rw [source.scalarFactorAtParameter.phaseWeightP_eq_nodalWeight
    source.restart_ge_two a i]
  simp only [parameterizedPolynomialEval]
  rw [show source.scalarFactorAtParameter.Q =
      source.Q source.parameter by rfl]
  have hroot : source.scalarFactorAtParameter.coreRoot source.restart_ge_two =
      source.germ.coreRoot source.parameter := by
    funext j
    exact source.scalarFactor_coreRoot j
  rw [hroot]

@[simp] theorem spectralParametricContinuedPhaseWeightQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    spectralParametricContinuedPhaseWeightQ source i
        ((source.parameter, a), 0) =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot
        source.parameter a i := by
  rw [spectralParametricContinuedPhaseWeightQ,
    oneStepParametricContinuedPhaseWeight_base _ _ _ _ _
      (spectralParametricCoreRoot_base source)]
  have hphase :
      source.scalarFactorAtParameter.phaseWeightQ source.restart_ge_two a i =
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot
          source.parameter a i := by
    simp only [ScalarEqualityFactorConfiguration.phaseWeightQ,
      scalarHopfPhaseWeightQ]
    rw [source.scalarFactor_coreRoot, source.scalarFactor_delta]
    rfl
  rw [← hphase]
  rw [source.scalarFactorAtParameter.phaseWeightQ_eq_nodalWeight
    source.restart_ge_two a i]
  simp only [parameterizedPolynomialEval]
  rw [show source.scalarFactorAtParameter.P =
      source.P source.parameter by rfl]
  have hroot : source.scalarFactorAtParameter.coreRoot source.restart_ge_two =
      source.germ.coreRoot source.parameter := by
    funext j
    exact source.scalarFactor_coreRoot j
  rw [hroot]

/-! ## The right root and old-weight correction -/

/-- The new right core root on the punctured chart. -/
def spectralParametricRightNewRoot {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qe : ℝ × ℝ) : ℝ :=
  qe.2⁻¹ + 1 + qe.2 ^ (2 * r - 2) *
    spectralParametricRightNewRootDisplacement source qe

def spectralParametricBoundedPhaseCorrectionP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let epsilon := qae.2
  let x := spectralParametricCoreRoot source
    (qae.1.1, epsilon) i
  let delta := epsilon ^ (2 * r - 2) *
    spectralParametricRightNewRootDisplacement source
      (qae.1.1, epsilon)
  (1 + epsilon * (1 - x)) /
    (1 + epsilon * (1 + delta - x))

def spectralParametricBoundedPhaseCorrectionQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let epsilon := qae.2
  let x := spectralParametricCoreRoot source
    (qae.1.1, epsilon) i
  let delta := epsilon ^ (2 * r - 2) *
    spectralParametricRightNewRootDisplacement source
      (qae.1.1, epsilon)
  (1 - epsilon * x) /
    (1 + epsilon * (1 + delta - x))

def spectralParametricBoundedPhaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  spectralParametricContinuedPhaseWeightP source i qae *
    spectralParametricBoundedPhaseCorrectionP source i qae

def spectralParametricBoundedPhaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (i : Fin (r + 2)) (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  spectralParametricContinuedPhaseWeightQ source i qae *
    spectralParametricBoundedPhaseCorrectionQ source i qae

private theorem spectralParametricKernelWeight_analyticData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
    let x := fun qae : (ℝ × ℝ) × ℝ ↦
      spectralParametricCoreRoot source (qae.1.1, qae.2) i
    let delta := fun qae : (ℝ × ℝ) × ℝ ↦ qae.2 ^ (2 * r - 2) *
      spectralParametricRightNewRootDisplacement source
        (qae.1.1, qae.2)
    AnalyticAt ℝ x base ∧ AnalyticAt ℝ delta base := by
  dsimp only
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
  have hqe : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base :=
    hq.prod hepsilon
  have hy : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricRightNewRootDisplacement source
          (qae.1.1, qae.2)) base := by
    change AnalyticAt ℝ
      (spectralParametricRightNewRootDisplacement source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base
    exact (spectralParametricRightNewRootDisplacement_analyticAt source
      ).comp_of_eq hqe rfl
  exact ⟨spectralParametricCoreRoot_apply_analyticAt source a i,
    (hepsilon.pow _).mul hy⟩

theorem spectralParametricBoundedPhaseCorrectionP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (spectralParametricBoundedPhaseCorrectionP source i)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
  obtain ⟨hx, hdelta⟩ :=
    spectralParametricKernelWeight_analyticData source a i
  unfold spectralParametricBoundedPhaseCorrectionP
  apply (analyticAt_const.add
    (hepsilon.mul (analyticAt_const.sub hx))).div
      (analyticAt_const.add
        (hepsilon.mul ((analyticAt_const.add hdelta).sub hx)))
  simp [base]

theorem spectralParametricBoundedPhaseCorrectionQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (spectralParametricBoundedPhaseCorrectionQ source i)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
  obtain ⟨hx, hdelta⟩ :=
    spectralParametricKernelWeight_analyticData source a i
  unfold spectralParametricBoundedPhaseCorrectionQ
  apply (analyticAt_const.sub (hepsilon.mul hx)).div
      (analyticAt_const.add
        (hepsilon.mul ((analyticAt_const.add hdelta).sub hx)))
  simp [base]

theorem spectralParametricBoundedPhaseWeightP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (spectralParametricBoundedPhaseWeightP source i)
      ((source.parameter, a), 0) :=
  (spectralParametricContinuedPhaseWeightP_analyticAt source a i).mul
    (spectralParametricBoundedPhaseCorrectionP_analyticAt source a i)

theorem spectralParametricBoundedPhaseWeightQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    AnalyticAt ℝ (spectralParametricBoundedPhaseWeightQ source i)
      ((source.parameter, a), 0) :=
  (spectralParametricContinuedPhaseWeightQ_analyticAt source a i).mul
    (spectralParametricBoundedPhaseCorrectionQ_analyticAt source a i)

@[simp] theorem spectralParametricBoundedPhaseCorrectionP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    spectralParametricBoundedPhaseCorrectionP source i
      ((source.parameter, a), 0) = 1 := by
  simp [spectralParametricBoundedPhaseCorrectionP]

@[simp] theorem spectralParametricBoundedPhaseCorrectionQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    spectralParametricBoundedPhaseCorrectionQ source i
      ((source.parameter, a), 0) = 1 := by
  simp [spectralParametricBoundedPhaseCorrectionQ]

@[simp] theorem spectralParametricBoundedPhaseWeightP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    spectralParametricBoundedPhaseWeightP source i
        ((source.parameter, a), 0) =
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot
        source.parameter a i := by
  simp [spectralParametricBoundedPhaseWeightP]

@[simp] theorem spectralParametricBoundedPhaseWeightQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) (i : Fin (r + 2)) :
    spectralParametricBoundedPhaseWeightQ source i
        ((source.parameter, a), 0) =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot
        source.parameter a i := by
  simp [spectralParametricBoundedPhaseWeightQ]

/-! ## The scaled new-right weights -/

def spectralParametricScaledFarPhaseWeightP {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let epsilon := qae.2
  let y := spectralParametricRightNewRootDisplacement source
    (qae.1.1, epsilon)
  let delta := epsilon ^ (2 * r - 2) * y
  let root := spectralParametricCoreRoot source (qae.1.1, epsilon)
  (1 + epsilon * (1 + delta - qae.1.2)) * y *
    spectralParametricHomogenizedEvalQ source
      ((qae.1.1, epsilon), 1 + delta) *
    ∏ i : Fin (r + 2),
      (1 + epsilon * (1 + delta - root i))⁻¹

def spectralParametricScaledFarPhaseWeightQ {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let epsilon := qae.2
  let y := spectralParametricRightNewRootDisplacement source
    (qae.1.1, epsilon)
  let delta := epsilon ^ (2 * r - 2) * y
  let root := spectralParametricCoreRoot source (qae.1.1, epsilon)
  (1 + epsilon * (1 + delta - qae.1.2)) * (1 + delta) *
    spectralParametricHomogenizedEvalP source
      ((qae.1.1, epsilon), 1 + delta) *
    ∏ i : Fin (r + 2),
      (1 + epsilon * (1 + delta - root i))⁻¹

private theorem spectralParametricScaledFarWeight_analyticData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
    let y := fun qae : (ℝ × ℝ) × ℝ ↦
      spectralParametricRightNewRootDisplacement source
        (qae.1.1, qae.2)
    let delta := fun qae : (ℝ × ℝ) × ℝ ↦ qae.2 ^ (2 * r - 2) * y qae
    AnalyticAt ℝ y base ∧ AnalyticAt ℝ delta base := by
  dsimp only
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
  have hqe : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base :=
    hq.prod hepsilon
  have hy : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricRightNewRootDisplacement source
          (qae.1.1, qae.2)) base := by
    change AnalyticAt ℝ
      (spectralParametricRightNewRootDisplacement source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base
    exact (spectralParametricRightNewRootDisplacement_analyticAt source
      ).comp_of_eq hqe rfl
  exact ⟨hy, (hepsilon.pow _).mul hy⟩

theorem spectralParametricScaledFarPhaseWeightP_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    AnalyticAt ℝ (spectralParametricScaledFarPhaseWeightP source)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have ha : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp hqa
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
  obtain ⟨hy, hdelta⟩ :=
    spectralParametricScaledFarWeight_analyticData source a
  have hhomArg : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        ((qae.1.1, qae.2), 1 + qae.2 ^ (2 * r - 2) *
          spectralParametricRightNewRootDisplacement source
            (qae.1.1, qae.2))) base :=
    (hq.prod hepsilon).prod (analyticAt_const.add hdelta)
  have hhomQ : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricHomogenizedEvalQ source
          ((qae.1.1, qae.2), 1 + qae.2 ^ (2 * r - 2) *
            spectralParametricRightNewRootDisplacement source
              (qae.1.1, qae.2))) base := by
    change AnalyticAt ℝ
      (spectralParametricHomogenizedEvalQ source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦
          ((qae.1.1, qae.2), 1 + qae.2 ^ (2 * r - 2) *
            spectralParametricRightNewRootDisplacement source
              (qae.1.1, qae.2))) base
    apply (spectralParametricHomogenizedEvalQ_analyticAt source 1
      ).comp_of_eq hhomArg
    have hexp : 2 * r - 2 ≠ 0 := by
      have hr := source.restart_ge_four
      omega
    simp [base, hexp]
  have hnodal : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        ∏ i : Fin (r + 2),
          (1 + qae.2 *
            (1 + qae.2 ^ (2 * r - 2) *
              spectralParametricRightNewRootDisplacement source
                (qae.1.1, qae.2) -
              spectralParametricCoreRoot source
                (qae.1.1, qae.2) i))⁻¹) base := by
    apply Finset.univ.analyticAt_fun_prod
    intro i _hi
    apply (analyticAt_const.add (hepsilon.mul
      ((analyticAt_const.add hdelta).sub
        (spectralParametricCoreRoot_apply_analyticAt source a i)))).inv
    simp [base]
  unfold spectralParametricScaledFarPhaseWeightP
  exact ((((analyticAt_const.add
    (hepsilon.mul ((analyticAt_const.add hdelta).sub ha))).mul hy).mul
      hhomQ).mul hnodal)

theorem spectralParametricScaledFarPhaseWeightQ_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    AnalyticAt ℝ (spectralParametricScaledFarPhaseWeightQ source)
      ((source.parameter, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  have hqa : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base :=
    analyticAt_fst
  have hq : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have ha : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp hqa
  have hepsilon : AnalyticAt ℝ (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base :=
    analyticAt_snd
  obtain ⟨hy, hdelta⟩ :=
    spectralParametricScaledFarWeight_analyticData source a
  have hhomArg : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        ((qae.1.1, qae.2), 1 + qae.2 ^ (2 * r - 2) *
          spectralParametricRightNewRootDisplacement source
            (qae.1.1, qae.2))) base :=
    (hq.prod hepsilon).prod (analyticAt_const.add hdelta)
  have hhomP : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        spectralParametricHomogenizedEvalP source
          ((qae.1.1, qae.2), 1 + qae.2 ^ (2 * r - 2) *
            spectralParametricRightNewRootDisplacement source
              (qae.1.1, qae.2))) base := by
    change AnalyticAt ℝ
      (spectralParametricHomogenizedEvalP source ∘
        fun qae : (ℝ × ℝ) × ℝ ↦
          ((qae.1.1, qae.2), 1 + qae.2 ^ (2 * r - 2) *
            spectralParametricRightNewRootDisplacement source
              (qae.1.1, qae.2))) base
    apply (spectralParametricHomogenizedEvalP_analyticAt source 1
      ).comp_of_eq hhomArg
    have hexp : 2 * r - 2 ≠ 0 := by
      have hr := source.restart_ge_four
      omega
    simp [base, hexp]
  have hnodal : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        ∏ i : Fin (r + 2),
          (1 + qae.2 *
            (1 + qae.2 ^ (2 * r - 2) *
              spectralParametricRightNewRootDisplacement source
                (qae.1.1, qae.2) -
              spectralParametricCoreRoot source
                (qae.1.1, qae.2) i))⁻¹) base := by
    apply Finset.univ.analyticAt_fun_prod
    intro i _hi
    apply (analyticAt_const.add (hepsilon.mul
      ((analyticAt_const.add hdelta).sub
        (spectralParametricCoreRoot_apply_analyticAt source a i)))).inv
    simp [base]
  unfold spectralParametricScaledFarPhaseWeightQ
  exact (((((analyticAt_const.add
    (hepsilon.mul ((analyticAt_const.add hdelta).sub ha))).mul
      (analyticAt_const.add hdelta)).mul hhomP).mul hnodal))

@[simp] theorem spectralParametricScaledFarPhaseWeightP_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    spectralParametricScaledFarPhaseWeightP source
      ((source.parameter, a), 0) = source.C0 := by
  have hexp : 2 * r - 2 ≠ 0 := by
    have hr := source.restart_ge_four
    omega
  simp [spectralParametricScaledFarPhaseWeightP, hexp]

@[simp] theorem spectralParametricScaledFarPhaseWeightQ_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (a : ℝ) :
    spectralParametricScaledFarPhaseWeightQ source
      ((source.parameter, a), 0) = 1 := by
  have hexp : 2 * r - 2 ≠ 0 := by
    have hr := source.restart_ge_four
    omega
  simp [spectralParametricScaledFarPhaseWeightQ, hexp]

end

end ProofProject
