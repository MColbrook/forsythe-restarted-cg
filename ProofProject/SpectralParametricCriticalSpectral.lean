module

public import ProofProject.SpectralCriticalOrientation
public import ProofProject.SpectralParametricTangentCarrier

@[expose] public section


/-!
# Dimension-independent normalized spectral data

This file constructs the normalized three-dimensional theta matrix
from the derivative of the critical map. It then defines the
reduced trace, constant coefficient, discriminant, and Hopf functional used
in Hopf crossing and proves their joint analyticity. The construction is
uniform in the restart length and does not assume the desired persistence
theorem.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

/-- Unknown-variable derivative of the normalized critical map. -/
def spectralParametricCriticalPartial
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) :
    SpectralCriticalVariable →L[ℝ] SpectralCriticalVariable :=
  fderiv ℝ (spectralNormalizedCriticalMap carrier) z ∘L
    ContinuousLinearMap.inr ℝ (ℝ × ℝ) SpectralCriticalVariable

/-- The partial derivative varies analytically at the zero-elevation source
critical point. -/
theorem spectralParametricCriticalPartial_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    AnalyticAt ℝ (spectralParametricCriticalPartial carrier)
      ((source.parameter, 0), spectralCriticalVariableValue source) := by
  let inr := ContinuousLinearMap.inr ℝ (ℝ × ℝ)
    SpectralCriticalVariable
  let precomp :
      (((ℝ × ℝ) × SpectralCriticalVariable) →L[ℝ]
          SpectralCriticalVariable) →L[ℝ]
        (SpectralCriticalVariable →L[ℝ]
          SpectralCriticalVariable) :=
    (ContinuousLinearMap.compL ℝ SpectralCriticalVariable
      ((ℝ × ℝ) × SpectralCriticalVariable)
      SpectralCriticalVariable).flip inr
  change AnalyticAt ℝ
    (precomp ∘ fderiv ℝ (spectralNormalizedCriticalMap carrier))
      ((source.parameter, 0), spectralCriticalVariableValue source)
  exact (precomp.analyticAt _).comp
    (spectralNormalizedCriticalMap_analyticAt carrier).fderiv

/-- Scaling of the two amplitude columns of the actual critical
Jacobian. -/
def spectralParametricScaledCriticalJacobian
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let L := spectralParametricCriticalPartial carrier z
  fun i j ↦ L (Pi.single j 1) i * ![1, z.2 1, z.2 2] j

theorem spectralParametricScaledCriticalJacobian_entry_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (i j : Fin 3) :
    AnalyticAt ℝ
      (fun z ↦ spectralParametricScaledCriticalJacobian
        carrier z i j)
      ((source.parameter, 0), spectralCriticalVariableValue source) := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  have hL := spectralParametricCriticalPartial_analyticAt carrier
  have hentry : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        spectralParametricCriticalPartial carrier z
          (Pi.single j 1) i) base := by
    let ev :
        ((SpectralCriticalVariable →L[ℝ]
            SpectralCriticalVariable) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ SpectralCriticalVariable
          (Pi.single j 1))
    change AnalyticAt ℝ
      (ev ∘ spectralParametricCriticalPartial carrier) base
    exact (ev.analyticAt _).comp hL
  have hx (k : Fin 3) : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2 k)
      base := by
    let ev : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) k
    change AnalyticAt ℝ (ev ∘ fun z :
      (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2) base
    exact (ev.analyticAt _).comp analyticAt_snd
  have hscale : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        (![1, z.2 1, z.2 2] : Fin 3 → ℝ) j) base := by
    fin_cases j
    · simpa using (analyticAt_const : AnalyticAt ℝ
        (fun _ : (ℝ × ℝ) × SpectralCriticalVariable ↦ (1 : ℝ))
          base)
    · simpa using hx 1
    · simpa using hx 2
  change AnalyticAt ℝ
    ((fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        spectralParametricCriticalPartial carrier z
          (Pi.single j 1) i) *
      fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        (![1, z.2 1, z.2 2] : Fin 3 → ℝ) j) base
  exact hentry.mul hscale

/-- The first theta column is the exact `kappa/ell` combination
of the column-scaled critical Jacobian, and the last two columns are retained
unchanged. -/
def spectralParametricCriticalThetaMatrix
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let Jc := spectralParametricScaledCriticalJacobian carrier z
  let qae := spectralCriticalQAE z.1 z.2
  let kappa := spectralParametricNormalizedKappa source qae
  let ell0 := spectralParametricNormalizedEll source qae 0
  let ell1 := spectralParametricNormalizedEll source qae 1
  fun i j ↦ ![kappa * Jc i 0 + ell0 * Jc i 1 + ell1 * Jc i 2,
    Jc i 1, Jc i 2] j

/-- Exact orientation identity, before specializing to the source
critical point. -/
theorem spectralParametricCriticalThetaMatrix_det
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) :
    (spectralParametricCriticalThetaMatrix carrier z).det =
      spectralParametricNormalizedKappa source
          (spectralCriticalQAE z.1 z.2) *
        (spectralParametricScaledCriticalJacobian carrier z).det := by
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    spectralParametricScaledCriticalJacobian carrier z
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    spectralParametricCriticalThetaMatrix carrier z
  change M.det =
    spectralParametricNormalizedKappa source
        (spectralCriticalQAE z.1 z.2) * J.det
  rw [Matrix.det_fin_three M, Matrix.det_fin_three J]
  simp [M, J, spectralParametricCriticalThetaMatrix]
  ring

/-- The scaled critical Jacobian remains nonsingular at the zero-elevation
source point.  The two extra determinant factors are precisely the positive
critical amplitudes. -/
theorem spectralParametricScaledCriticalJacobian_base_det_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (spectralParametricScaledCriticalJacobian carrier
      ((source.parameter, 0),
        spectralCriticalVariableValue source)).det ≠ 0 := by
  let z₀ : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  let L := spectralParametricCriticalPartial carrier z₀
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix' L.toLinearMap
  have hUdet : U.det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    intro hzero
    have hker : L.toLinearMap.ker ≠ ⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero
    apply hker
    rw [LinearMap.ker_eq_bot]
    exact (spectralNormalizedCriticalMap_partial_isInvertible
      carrier).injective
  have hdet :
      (spectralParametricScaledCriticalJacobian carrier z₀).det =
        U.det * z₀.2 1 * z₀.2 2 := by
    have hentry (i j : Fin 3) : L (Pi.single j 1) i = U i j := by
      simp [U, LinearMap.toMatrix'_apply]
    have hentry' (i j : Fin 3) :
        spectralParametricCriticalPartial carrier z₀
            (Pi.single j 1) i = U i j := by
      simpa [L] using hentry i j
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      spectralParametricScaledCriticalJacobian carrier z₀
    change J.det = U.det * z₀.2 1 * z₀.2 2
    rw [Matrix.det_fin_three J, Matrix.det_fin_three U]
    dsimp [J, spectralParametricScaledCriticalJacobian]
    simp_rw [hentry']
    simp
    ring
  have hamp0 : z₀.2 1 ≠ 0 := by
    simpa [z₀, spectralCriticalVariableValue] using
      (source.amplitude_pos (0 : Fin 2)).ne'
  have hamp1 : z₀.2 2 ≠ 0 := by
    simpa [z₀, spectralCriticalVariableValue] using
      (source.amplitude_pos (1 : Fin 2)).ne'
  rw [show ((source.parameter, 0),
      spectralCriticalVariableValue source) = z₀ by rfl, hdet]
  exact mul_ne_zero (mul_ne_zero hUdet hamp0) hamp1

/-- The normalized theta matrix is nonsingular at the zero-elevation source
point. This is the determinant content of the orientation identity. -/
theorem spectralParametricCriticalThetaMatrix_base_det_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (spectralParametricCriticalThetaMatrix carrier
      ((source.parameter, 0),
        spectralCriticalVariableValue source)).det ≠ 0 := by
  have hcore (i : Fin (r + 2)) :
      source.germ.coreRoot source.parameter i ≠
        source.germ.recovery source.parameter := by
    intro hi
    have hpos := source.phaseP_pos i
    unfold scalarHopfPhaseWeightP at hpos
    rw [hi] at hpos
    simp at hpos
  have hDelta :
      (scalarHopfDelta source.germ.coreRoot source.parameter).eval
          (source.germ.recovery source.parameter) ≠ 0 := by
    simp only [scalarHopfDelta, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _hi
    exact sub_ne_zero.mpr (Ne.symm (hcore i))
  have hkappa : spectralParametricNormalizedKappa source
      ((source.parameter, source.germ.recovery source.parameter), 0) ≠ 0 := by
    rw [spectralParametricNormalizedKappa_base]
    exact div_ne_zero (mul_ne_zero (by norm_num) hDelta) source.C0_pos.ne'
  rw [spectralParametricCriticalThetaMatrix_det]
  exact mul_ne_zero hkappa
    (spectralParametricScaledCriticalJacobian_base_det_ne_zero carrier)

private theorem spectralCriticalQAE_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r} :
    AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
        spectralCriticalQAE z.1 z.2)
      ((source.parameter, 0), spectralCriticalVariableValue source) := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  have hp : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.1)
      base := analyticAt_fst
  have hx : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2)
      base := analyticAt_snd
  have hq : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.1.1)
      base := analyticAt_fst.comp hp
  have hepsilon : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.1.2)
      base := analyticAt_snd.comp hp
  have ha : AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2 0)
      base := by
    let ev : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) 0
    change AnalyticAt ℝ (ev ∘ fun z :
      (ℝ × ℝ) × SpectralCriticalVariable ↦ z.2) base
    exact (ev.analyticAt _).comp hx
  exact (hq.prod ha).prod hepsilon

@[simp] private theorem spectralCriticalQAE_base
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r} :
    spectralCriticalQAE (source.parameter, 0)
        (spectralCriticalVariableValue source) =
      ((source.parameter, source.germ.recovery source.parameter), 0) := by
  rfl

theorem spectralParametricCriticalThetaMatrix_entry_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (i j : Fin 3) :
    AnalyticAt ℝ
      (fun z ↦ spectralParametricCriticalThetaMatrix carrier z i j)
      ((source.parameter, 0), spectralCriticalVariableValue source) := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  have hqae := spectralCriticalQAE_analyticAt
    (source := source)
  have hkappa : AnalyticAt ℝ
      (fun z ↦ spectralParametricNormalizedKappa source
        (spectralCriticalQAE z.1 z.2)) base := by
    change AnalyticAt ℝ
      (spectralParametricNormalizedKappa source ∘
        fun z ↦ spectralCriticalQAE z.1 z.2) base
    exact (spectralParametricNormalizedKappa_analyticAt source).comp_of_eq
      hqae spectralCriticalQAE_base
  have hell (g : Fin 2) : AnalyticAt ℝ
      (fun z ↦ spectralParametricNormalizedEll source
        (spectralCriticalQAE z.1 z.2) g) base := by
    change AnalyticAt ℝ
      ((fun qae ↦ spectralParametricNormalizedEll source qae g) ∘
        fun z ↦ spectralCriticalQAE z.1 z.2) base
    exact (spectralParametricNormalizedEll_analyticAt source g).comp_of_eq
      hqae spectralCriticalQAE_base
  have hJ (k l : Fin 3) : AnalyticAt ℝ
      (fun z ↦ spectralParametricScaledCriticalJacobian
        carrier z k l) base :=
    spectralParametricScaledCriticalJacobian_entry_analyticAt
      carrier k l
  have hfirst : AnalyticAt ℝ
      (fun z ↦
        spectralParametricNormalizedKappa source
            (spectralCriticalQAE z.1 z.2) *
          spectralParametricScaledCriticalJacobian carrier z i 0 +
        spectralParametricNormalizedEll source
            (spectralCriticalQAE z.1 z.2) 0 *
          spectralParametricScaledCriticalJacobian carrier z i 1 +
        spectralParametricNormalizedEll source
            (spectralCriticalQAE z.1 z.2) 1 *
          spectralParametricScaledCriticalJacobian carrier z i 2) base :=
    ((hkappa.mul (hJ i 0)).add ((hell 0).mul (hJ i 1))).add
      ((hell 1).mul (hJ i 2))
  fin_cases j
  · exact hfirst
  · exact hJ i 1
  · exact hJ i 2

/-- Nonsingularity of the normalized theta matrix persists on a full joint
neighborhood of `(q, epsilon; a, c₋, c₊)`. -/
theorem spectralParametricCriticalThetaMatrix_det_eventually_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∀ᶠ z in nhds
        ((source.parameter, 0), spectralCriticalVariableValue source),
      (spectralParametricCriticalThetaMatrix carrier z).det ≠ 0 := by
  have hdet : AnalyticAt ℝ
      (fun z ↦ (spectralParametricCriticalThetaMatrix carrier z).det)
      ((source.parameter, 0),
        spectralCriticalVariableValue source) := by
    simp only [Matrix.det_apply']
    apply Finset.univ.analyticAt_fun_sum
    intro sigma _hsigma
    exact analyticAt_const.mul
      (Finset.univ.analyticAt_fun_prod fun i _hi ↦
        spectralParametricCriticalThetaMatrix_entry_analyticAt
          carrier (sigma i) i)
  exact hdet.continuousAt.eventually_ne
    (spectralParametricCriticalThetaMatrix_base_det_ne_zero carrier)

/-- Trace of the nontrivial quadratic theta factor, after removing the
universal real root `2`. -/
def spectralParametricCriticalThetaReducedTrace
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) : ℝ :=
  let M := spectralParametricCriticalThetaMatrix carrier z
  M 0 0 + M 1 1 + M 2 2 - 2

/-- Constant coefficient of the nontrivial quadratic theta factor. -/
def spectralParametricCriticalThetaConstant
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) : ℝ :=
  (spectralParametricCriticalThetaMatrix carrier z).det / 2

def spectralParametricCriticalThetaDiscriminant
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) : ℝ :=
  spectralParametricCriticalThetaReducedTrace carrier z ^ 2 -
    4 * spectralParametricCriticalThetaConstant carrier z

/-- The dimension-independent actual normalized Hopf functional. -/
def spectralParametricCriticalHopfFunctional
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    (z : (ℝ × ℝ) × SpectralCriticalVariable) : ℝ :=
  spectralParametricCriticalThetaReducedTrace carrier z / 2 -
    spectralParametricCriticalThetaDiscriminant carrier z / 4

/-- All four normalized spectral invariants are analytic at the source
critical point. -/
theorem spectralParametricCriticalSpectralInvariants_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    AnalyticAt ℝ
        (spectralParametricCriticalThetaReducedTrace carrier)
        ((source.parameter, 0), spectralCriticalVariableValue source) ∧
      AnalyticAt ℝ
        (spectralParametricCriticalThetaConstant carrier)
        ((source.parameter, 0), spectralCriticalVariableValue source) ∧
      AnalyticAt ℝ
        (spectralParametricCriticalThetaDiscriminant carrier)
        ((source.parameter, 0), spectralCriticalVariableValue source) ∧
      AnalyticAt ℝ
        (spectralParametricCriticalHopfFunctional carrier)
        ((source.parameter, 0), spectralCriticalVariableValue source) := by
  let base : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), spectralCriticalVariableValue source)
  let M := fun z : (ℝ × ℝ) × SpectralCriticalVariable ↦
    spectralParametricCriticalThetaMatrix carrier z
  have hM (i j : Fin 3) : AnalyticAt ℝ (fun z ↦ M z i j) base :=
    spectralParametricCriticalThetaMatrix_entry_analyticAt
      carrier i j
  have htrace : AnalyticAt ℝ
      (spectralParametricCriticalThetaReducedTrace carrier) base := by
    change AnalyticAt ℝ
      (fun z ↦ M z 0 0 + M z 1 1 + M z 2 2 - 2) base
    exact (((hM 0 0).add (hM 1 1)).add (hM 2 2)).sub analyticAt_const
  have hdet : AnalyticAt ℝ (fun z ↦ (M z).det) base := by
    simp only [Matrix.det_apply']
    apply Finset.univ.analyticAt_fun_sum
    intro sigma _hsigma
    exact analyticAt_const.mul
      (Finset.univ.analyticAt_fun_prod fun i _hi ↦ hM (sigma i) i)
  have hconstant : AnalyticAt ℝ
      (spectralParametricCriticalThetaConstant carrier) base := by
    change AnalyticAt ℝ (fun z ↦ (M z).det / 2) base
    exact hdet.div analyticAt_const (by norm_num)
  have hdisc : AnalyticAt ℝ
      (spectralParametricCriticalThetaDiscriminant carrier) base := by
    exact (htrace.pow 2).sub (analyticAt_const.mul hconstant)
  have hhopf : AnalyticAt ℝ
      (spectralParametricCriticalHopfFunctional carrier) base := by
    exact (htrace.div analyticAt_const (by norm_num)).sub
      (hdisc.div analyticAt_const (by norm_num))
  exact ⟨htrace, hconstant, hdisc, hhopf⟩

/-- Substitute any analytic critical branch into the normalized Hopf
functional. -/
theorem spectralParametricCriticalHopfFunctional_along_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source)
    {critical : ℝ × ℝ → SpectralCriticalVariable}
    (hcritical : AnalyticAt ℝ critical (source.parameter, 0))
    (hcriticalBase : critical (source.parameter, 0) =
      spectralCriticalVariableValue source) :
    AnalyticAt ℝ
      (fun p ↦ spectralParametricCriticalHopfFunctional carrier
        (p, critical p)) (source.parameter, 0) := by
  have hhopf :=
    (spectralParametricCriticalSpectralInvariants_analyticAt
      carrier).2.2.2
  have hgraph : AnalyticAt ℝ (fun p ↦ (p, critical p))
      (source.parameter, 0) := analyticAt_id.prod hcritical
  exact hhopf.comp_of_eq hgraph (by simp [hcriticalBase])

/-- The canonical Schur-complement carrier has an unconditional normalized
critical branch. -/
theorem SpectralElevatableHopfConfiguration.exists_parametricCriticalBranch
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∃ critical : ℝ × ℝ → SpectralCriticalVariable,
      critical (source.parameter, 0) =
          spectralCriticalVariableValue source ∧
      AnalyticAt ℝ critical (source.parameter, 0) ∧
      ∀ᶠ p in nhds (source.parameter, 0),
        spectralNormalizedCriticalMap
          (spectralParametricNormalizedTangentJetCarrier source)
          (p, critical p) = 0 :=
  exists_spectralNormalizedCriticalBranch_of_tangentCarrier'
    (spectralParametricNormalizedTangentJetCarrier source)

end

end ProofProject
