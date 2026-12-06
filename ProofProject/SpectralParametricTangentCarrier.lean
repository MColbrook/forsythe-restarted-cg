module

public import ProofProject.SpectralParametricKernelZeroSlice

@[expose] public section


/-!
# The generic normalized tangent carrier

This module gives the Schur-complement kernels into the normalized tangent
jets used by the critical-map continuation. The zero slice is identified
with an actual source tangent-construction witness by the generic moment
theorem in `SpectralParametricKernelZeroSlice`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 3000000

/-- The normalized returned `P`-phase tangent polynomial evaluated at `t`. -/
def spectralParametricNormalizedTangentPValue {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (g : Fin 2) (t : ℝ) : ℝ :=
  let x := spectralParametricExternalRoot source
    (qae.1.1, qae.2) g
  (-4) * spectralParametricNormalizedPValue source qae x *
    spectralParametricKernelExtensionP source qae t x

/-- The normalized returned `Q`-phase tangent polynomial evaluated at `t`.
The factor `(1 + epsilon)⁻¹` is the block scaling. -/
def spectralParametricNormalizedTangentQValue {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r)
    (qae : (ℝ × ℝ) × ℝ) (g : Fin 2) (t : ℝ) : ℝ :=
  let x := spectralParametricExternalRoot source
    (qae.1.1, qae.2) g
  4 / (1 + qae.2) *
    spectralParametricNormalizedPValue source qae x *
    spectralParametricKernelExtensionQ source qae t x

/-- Joint analyticity of the generic normalized `P` tangent jet. -/
theorem spectralParametricNormalizedTangentPValue_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) (t : ℝ) :
    AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        spectralParametricNormalizedTangentPValue
          source z.1 g z.2)
      (((source.parameter, source.germ.recovery source.parameter), 0), t) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  let zbase : (((ℝ × ℝ) × ℝ) × ℝ) := (base, t)
  let x := fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
    spectralParametricExternalRoot source
      (z.1.1.1, z.1.2) g
  have hxBase : spectralParametricExternalRoot source
      (source.parameter, 0) g = source.germ.externalRoot source.parameter g := by
    simp [spectralParametricExternalRoot]
  have hx : AnalyticAt ℝ x zbase := by
    have hroot := spectralParametricExternalRoot_apply_analyticAt
      source a g
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricExternalRoot source
          (qae.1.1, qae.2) g) ∘
        fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦ z.1) zbase
    exact hroot.comp_of_eq analyticAt_fst rfl
  have hP : AnalyticAt ℝ
      (fun z ↦ spectralParametricNormalizedPValue source z.1 (x z))
      zbase :=
    (spectralParametricNormalizedPValue_analyticAt_comp source a
      (spectralParametricExternalRoot_apply_analyticAt source a g)
      ).comp_of_eq analyticAt_fst rfl
  have hmap : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        (z.1, (z.2, x z))) zbase :=
    analyticAt_fst.prod (analyticAt_snd.prod hx)
  have hkernel : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        spectralParametricKernelExtensionP source
          z.1 z.2 (x z)) zbase := by
    have hjoint := spectralParametricKernelExtensionP_joint_analyticAt
      source t (source.germ.externalRoot source.parameter g)
    change AnalyticAt ℝ
      ((fun y : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
          spectralParametricKernelExtensionP source
            y.1 y.2.1 y.2.2) ∘
        fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
          (z.1, (z.2, x z))) zbase
    exact hjoint.comp_of_eq hmap (by
      simp [zbase, base, a, x, hxBase])
  unfold spectralParametricNormalizedTangentPValue
  exact (analyticAt_const.mul hP).mul hkernel

/-- Joint analyticity of the generic normalized `Q` tangent jet. -/
theorem spectralParametricNormalizedTangentQValue_joint_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (g : Fin 2) (t : ℝ) :
    AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        spectralParametricNormalizedTangentQValue
          source z.1 g z.2)
      (((source.parameter, source.germ.recovery source.parameter), 0), t) := by
  let a := source.germ.recovery source.parameter
  let base : (ℝ × ℝ) × ℝ := ((source.parameter, a), 0)
  let zbase : (((ℝ × ℝ) × ℝ) × ℝ) := (base, t)
  let x := fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
    spectralParametricExternalRoot source
      (z.1.1.1, z.1.2) g
  have hxBase : spectralParametricExternalRoot source
      (source.parameter, 0) g = source.germ.externalRoot source.parameter g := by
    simp [spectralParametricExternalRoot]
  have hx : AnalyticAt ℝ x zbase := by
    have hroot := spectralParametricExternalRoot_apply_analyticAt
      source a g
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricExternalRoot source
          (qae.1.1, qae.2) g) ∘
        fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦ z.1) zbase
    exact hroot.comp_of_eq analyticAt_fst rfl
  have hP : AnalyticAt ℝ
      (fun z ↦ spectralParametricNormalizedPValue source z.1 (x z))
      zbase :=
    (spectralParametricNormalizedPValue_analyticAt_comp source a
      (spectralParametricExternalRoot_apply_analyticAt source a g)
      ).comp_of_eq analyticAt_fst rfl
  have hepsilon : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦ z.1.2) zbase :=
    analyticAt_snd.comp analyticAt_fst
  have hden : 1 + zbase.1.2 ≠ 0 := by simp [zbase, base]
  have hmap : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        (z.1, (z.2, x z))) zbase :=
    analyticAt_fst.prod (analyticAt_snd.prod hx)
  have hkernel : AnalyticAt ℝ
      (fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        spectralParametricKernelExtensionQ source
          z.1 z.2 (x z)) zbase := by
    have hjoint := spectralParametricKernelExtensionQ_joint_analyticAt
      source t (source.germ.externalRoot source.parameter g)
    change AnalyticAt ℝ
      ((fun y : (((ℝ × ℝ) × ℝ) × (ℝ × ℝ)) ↦
          spectralParametricKernelExtensionQ source
            y.1 y.2.1 y.2.2) ∘
        fun z : (((ℝ × ℝ) × ℝ) × ℝ) ↦
          (z.1, (z.2, x z))) zbase
    exact hjoint.comp_of_eq hmap (by
      simp [zbase, base, a, x, hxBase])
  unfold spectralParametricNormalizedTangentQValue
  exact (((analyticAt_const.div (analyticAt_const.add hepsilon) hden).mul
    hP).mul hkernel)

/-- The Schur kernels furnish the normalized tangent-jet carrier required by
the generic critical-map continuation. -/
def spectralParametricNormalizedTangentJetCarrier {r : ℕ}
    (source : SpectralElevatableHopfConfiguration r) :
    SpectralNormalizedTangentJetCarrier source where
  pValue := spectralParametricNormalizedTangentPValue source
  qValue := spectralParametricNormalizedTangentQValue source
  p_joint_analyticAt :=
    spectralParametricNormalizedTangentPValue_joint_analyticAt source
  q_joint_analyticAt :=
    spectralParametricNormalizedTangentQValue_joint_analyticAt source
  zeroSlice_witness := by
    have hkernel := spectralParametricKernel_zeroSlice_eventually source
    have hfst : Tendsto Prod.fst
        (nhds (source.parameter, source.germ.recovery source.parameter))
        (nhds source.parameter) := continuousAt_fst
    have hrootPair := hfst.eventually
      (spectralParametricExternalRoot_zeroSlice_eventuallyEq source)
    filter_upwards [hkernel, hrootPair] with qa hkernel hroot
    rcases qa with ⟨q, a⟩
    dsimp only at hkernel hroot ⊢
    intro g
    rcases hkernel g with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro t
    have hrootg : spectralParametricExternalRoot source (q, 0) g =
        source.germ.externalRoot q g := congrFun hroot g
    have hKP := (hw t).1
    have hKQ := (hw t).2
    rw [hrootg] at hKP hKQ
    constructor
    · unfold spectralParametricNormalizedTangentPValue
      dsimp only
      rw [hrootg, hKP,
        spectralParametricNormalizedPValue_zero]
      simp [ScalarHopfTangentRateWitness.pPolynomial]
    · unfold spectralParametricNormalizedTangentQValue
      dsimp only
      rw [hrootg, hKQ,
        spectralParametricNormalizedPValue_zero]
      simp [ScalarHopfTangentRateWitness.qPolynomial]

end

end ProofProject
