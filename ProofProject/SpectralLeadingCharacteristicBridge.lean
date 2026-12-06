module

public import ProofProject.SpectralParametricCriticalCharacteristic

@[expose] public section


/-!
# The source leading Jacobian in block coordinates

This module identifies the actual source scalar-field derivative with the
dimension-independent block matrix used by the Schur reduction.
-/

namespace ProofProject

noncomputable section

open Filter Matrix Polynomial

set_option maxHeartbeats 5000000

/-- Move the intrinsic-normal coordinate past the factor-normal block while
retaining the recovery and external coordinates. -/
def spectralBlockComponentShuffle (r : ℕ) :
    ((Fin 1 ⊕ Fin (r - 1)) ⊕ (Fin 1 ⊕ Fin 2)) ≃
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin (r - 1) ⊕ Fin 2)) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl u) => Sum.inl (Sum.inr u)
    | Sum.inr (Sum.inr phi) => Sum.inr (Sum.inr phi)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr u) => Sum.inr (Sum.inl u)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr phi) => Sum.inr (Sum.inr phi)
  left_inv x := by rcases x with (⟨a | b⟩ | ⟨u | phi⟩) <;> rfl
  right_inv x := by rcases x with (⟨a | u⟩ | ⟨b | phi⟩) <;> rfl

/-- Split the three-dimensional `(u,phi₋,phi₊)` block without any
arithmetic casts in the computational rules. -/
def spectralFinThreeIntrinsicExternalEquiv :
    Fin 3 ≃ (Fin 1 ⊕ Fin 2) where
  toFun i := ![Sum.inl (0 : Fin 1),
    Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)] i
  invFun
    | Sum.inl _ => 0
    | Sum.inr g => ![(1 : Fin 3), 2] g
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with i | i <;> fin_cases i <;> rfl

/-- The generic block order `(a,B;u,phi)` as an exact permutation of
the scalar field's flattened order `(a,u,B,phi)`. -/
def spectralBlockStateEquiv {r : ℕ} (hr : 1 ≤ r) :
    ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) ≃ Fin (r + 3) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1 ⊕ Fin (r - 1)))
      spectralFinThreeIntrinsicExternalEquiv).trans <|
    (spectralBlockComponentShuffle r).trans <|
      (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := 1))
          (finSumFinEquiv (m := r - 1) (n := 2))).trans <|
        (finSumFinEquiv (m := 2) (n := (r - 1) + 2)).trans <|
          finCongr (by omega)

@[simp] theorem spectralBlockStateEquiv_recovery
    {r : ℕ} (hr : 1 ≤ r) (i : Fin 1) :
    spectralBlockStateEquiv hr (Sum.inl (Sum.inl i)) =
      (0 : Fin (r + 3)) := by
  fin_cases i
  apply Fin.ext
  simp [spectralBlockStateEquiv,
    spectralBlockComponentShuffle,
    spectralFinThreeIntrinsicExternalEquiv, finSumFinEquiv]

@[simp] theorem spectralBlockStateEquiv_factor
    {r : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) :
    spectralBlockStateEquiv hr (Sum.inl (Sum.inr j)) =
      ⟨(j : ℕ) + 2, by omega⟩ := by
  apply Fin.ext
  simp [spectralBlockStateEquiv,
    spectralBlockComponentShuffle,
    spectralFinThreeIntrinsicExternalEquiv, finSumFinEquiv]
  omega

@[simp] theorem spectralBlockStateEquiv_intrinsic
    {r : ℕ} (hr : 1 ≤ r) :
    spectralBlockStateEquiv hr
        (Sum.inr (0 : Fin 3)) =
      (1 : Fin (r + 3)) := by
  apply Fin.ext
  simp [spectralBlockStateEquiv,
    spectralBlockComponentShuffle,
    spectralFinThreeIntrinsicExternalEquiv, finSumFinEquiv]

@[simp] theorem spectralBlockStateEquiv_external
    {r : ℕ} (hr : 1 ≤ r) (g : Fin 2) :
    spectralBlockStateEquiv hr
        (Sum.inr (Fin.cast (by omega) g.succ)) =
      ⟨r + 1 + (g : ℕ), by omega⟩ := by
  apply Fin.ext
  fin_cases g <;>
  simp [spectralBlockStateEquiv,
    spectralBlockComponentShuffle,
    spectralFinThreeIntrinsicExternalEquiv, finSumFinEquiv] <;>
  omega

/-! ## Coefficients of the actual source leading derivative -/

def spectralLeadingKappa
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : ℝ :=
  2 * (scalarHopfDelta source.germ.coreRoot q).eval
      (source.germ.recovery q) / source.C0

def spectralLeadingNormalBalance
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) : ℝ :=
  ∑ g : Fin 2, source.germ.amplitude q g *
    scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g

def spectralLeadingP
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : ℝ :=
  deriv (fun t ↦ spectralLeadingNormalBalance source q
    (source.germ.recovery q + t)) 0

def spectralLeadingQ
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (j : Fin (r - 1)) : ℝ :=
  ∑ g : Fin 2, source.germ.amplitude q g *
    deriv (fun t ↦ source.germ.tangent q
      (source.germ.recovery q + t) g j) 0

def spectralLeadingWeightedNormal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (g : Fin 2) : ℝ :=
  source.germ.amplitude q g *
    scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q
      (source.germ.recovery q) g

def spectralLeadingWeightedTangent
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (j : Fin (r - 1)) (g : Fin 2) : ℝ :=
  source.germ.amplitude q g *
    source.germ.tangent q (source.germ.recovery q) g j

def spectralLeadingEll
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (h : Fin 2) : ℝ :=
  scalarHopfEll source.germ.coreRoot source.germ.externalRoot source.C0 q
    (source.germ.recovery q) h

def spectralLeadingD
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (h : Fin 2) (j : Fin (r - 1)) : ℝ :=
  scalarHopfDApply source.restart_ge_two source.germ.coreRoot
    source.germ.externalRoot source.C0 q h (Pi.single j 1)

/-- The external factor functional is linear in all factor-normal
coordinates. -/
def scalarHopfDApplyLinearMap
    {r : ℕ} (hr : 2 ≤ r)
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ) (C0 q : ℝ)
    (h : Fin 2) : (Fin (r - 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun := scalarHopfDApply hr coreRoot externalRoot C0 q h
  map_add' B B' := by
    have hvariation : scalarHopfHVariation hr (B + B') =
        scalarHopfHVariation hr B + scalarHopfHVariation hr B' := by
      unfold scalarHopfHVariation
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp
      ring
    change scalarHopfDApply hr coreRoot externalRoot C0 q h (B + B') = _
    simp only [scalarHopfDApply, hvariation, eval_add, Pi.add_apply]
    ring
  map_smul' c B := by
    have hvariation : scalarHopfHVariation hr (c • B) =
        C c * scalarHopfHVariation hr B := by
      unfold scalarHopfHVariation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp
      ring
    change scalarHopfDApply hr coreRoot externalRoot C0 q h (c • B) = _
    simp only [scalarHopfDApply, hvariation, eval_mul, eval_C,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem scalarHopfDApply_eq_sum_basis
    {r : ℕ} (hr : 2 ≤ r)
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ) (C0 q : ℝ)
    (h : Fin 2) (B : Fin (r - 1) → ℝ) :
    scalarHopfDApply hr coreRoot externalRoot C0 q h B =
      ∑ j : Fin (r - 1),
        scalarHopfDApply hr coreRoot externalRoot C0 q h
          (Pi.single j 1) * B j := by
  let L := scalarHopfDApplyLinearMap hr coreRoot externalRoot C0 q h
  calc
    scalarHopfDApply hr coreRoot externalRoot C0 q h B = L B := rfl
    _ = L (∑ j : Fin (r - 1), B j • Pi.single j 1) := by
      congr 1
      funext i
      simp [Pi.single_apply]
    _ = ∑ j : Fin (r - 1), L (B j • Pi.single j 1) := by
      rw [map_sum]
    _ = ∑ j : Fin (r - 1),
        scalarHopfDApply hr coreRoot externalRoot C0 q h
          (Pi.single j 1) * B j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      dsimp only [L, scalarHopfDApplyLinearMap]
      change B j * scalarHopfDApply hr coreRoot externalRoot C0 q h
          (Pi.single j 1) = _
      ring

/-! ## Joint zero-slice identification of the actual critical system -/

/-- The source critical equations with the source parameter left free. -/
def spectralActualCriticalMapAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : ℝ × SpectralCriticalVariable) :
    SpectralCriticalVariable :=
  let q := z.1
  let x := z.2
  let a := x 0
  let c := spectralCriticalAmplitudes x
  ![∑ g : Fin 2, c g *
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g,
    (∑ g : Fin 2, c g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q 0
        (source.germ.tangent q a g)) - 2,
    (∑ g : Fin 2, c g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q 1
        (source.germ.tangent q a g)) - 2]

/-- The normalized critical system and the source critical system
agree as a joint germ in `(q,a,c₋,c₊)` on the zero-elevation slice. -/
theorem spectralNormalizedCriticalMap_joint_zeroSlice_eventuallyEq_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fun z : ℝ × SpectralCriticalVariable ↦
      spectralNormalizedCriticalMap carrier ((z.1, 0), z.2)) =ᶠ[
        nhds (source.parameter, spectralCriticalVariableValue source)]
      spectralActualCriticalMapAt source := by
  let base : ℝ × SpectralCriticalVariable :=
    (source.parameter, spectralCriticalVariableValue source)
  have hq : Tendsto (fun z : ℝ × SpectralCriticalVariable ↦ z.1)
      (nhds base) (nhds source.parameter) := by
    have hfst : ContinuousAt
        (fun z : ℝ × SpectralCriticalVariable ↦ z.1) base :=
      continuousAt_fst
    simpa [base] using hfst.tendsto
  have ha : ContinuousAt
      (fun z : ℝ × SpectralCriticalVariable ↦ z.2 0) base := by
    let ev : SpectralCriticalVariable →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
    exact ev.continuous.continuousAt.comp continuousAt_snd
  have hqa : Tendsto
      (fun z : ℝ × SpectralCriticalVariable ↦ (z.1, z.2 0))
      (nhds base)
      (nhds (source.parameter, source.germ.recovery source.parameter)) := by
    have hfst : ContinuousAt
        (fun z : ℝ × SpectralCriticalVariable ↦ z.1) base :=
      continuousAt_fst
    have hpair := hfst.prodMk ha
    simpa [base, spectralCriticalVariableValue] using hpair.tendsto
  have hroots := hq.eventually
    (spectralParametricExternalRoot_zeroSlice_eventuallyEq source)
  have hrates := hqa.eventually carrier.rate_zeroSlice_eventually
  filter_upwards [hroots, hrates] with z hroots hrates
  funext i
  fin_cases i
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralActualCriticalMapAt, spectralCriticalQAE,
      spectralCriticalAmplitudes,
      spectralParametricNormalizedNormalCoeff_zero_of_externalRoot_eq,
      hroots]
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralActualCriticalMapAt, spectralCriticalQAE,
      spectralCriticalAmplitudes, hrates]
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralActualCriticalMapAt, spectralCriticalQAE,
      spectralCriticalAmplitudes, hrates]

/-- The source critical system is analytic at the retained Hopf
point. This follows from the normalized joint germ, rather than from any
separate formula-level regularity assumption. -/
theorem spectralActualCriticalMapAt_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    AnalyticAt ℝ (spectralActualCriticalMapAt source)
      (source.parameter, spectralCriticalVariableValue source) := by
  let F := spectralNormalizedCriticalMap carrier
  let G : ℝ × SpectralCriticalVariable →
      SpectralCriticalVariable :=
    fun z ↦ F ((z.1, 0), z.2)
  have hinsert : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦
        ((z.1, (0 : ℝ)), z.2))
      (source.parameter, spectralCriticalVariableValue source) :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hG : AnalyticAt ℝ G
      (source.parameter, spectralCriticalVariableValue source) := by
    change AnalyticAt ℝ
      (F ∘ fun z : ℝ × SpectralCriticalVariable ↦
        ((z.1, (0 : ℝ)), z.2)) _
    exact (spectralNormalizedCriticalMap_analyticAt carrier).comp_of_eq
      hinsert (by rfl)
  have hgerm : G =ᶠ[
      nhds (source.parameter, spectralCriticalVariableValue source)]
      spectralActualCriticalMapAt source := by
    simpa [G, F] using
      spectralNormalizedCriticalMap_joint_zeroSlice_eventuallyEq_actual
        carrier
  exact hG.congr hgerm

/-- The actual critical system is differentiable at every point of the
retained critical curve sufficiently close to the source parameter. -/
theorem spectralActualCriticalMapAt_canonicalCurve_eventually_differentiable
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∀ᶠ q in nhds source.parameter,
      DifferentiableAt ℝ (spectralActualCriticalMapAt source)
        (q, spectralCriticalVariableCurve source q) := by
  have hgraph : Tendsto
      (fun q ↦ (q, spectralCriticalVariableCurve source q))
      (nhds source.parameter)
      (nhds (source.parameter, spectralCriticalVariableValue source)) := by
    simpa using tendsto_id.prodMk_nhds
      (spectralCriticalVariableCurve_analyticAt source).continuousAt
  have hnear := hgraph.eventually
    (spectralActualCriticalMapAt_analyticAt carrier).eventually_analyticAt
  filter_upwards [hnear] with q hq
  exact hq.differentiableAt

private theorem fderiv_prod_slice_eq_comp_inr
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (p : P) (x : E)
    (hf : DifferentiableAt ℝ f (p, x)) :
    fderiv ℝ (fun y ↦ f (p, y)) x =
      fderiv ℝ f (p, x) ∘L ContinuousLinearMap.inr ℝ P E := by
  have hinsert : HasFDerivAt (fun y : E ↦ (p, y))
      (ContinuousLinearMap.inr ℝ P E) x :=
    (hasFDerivAt_const (x := x) (c := p)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x)
  exact (hf.hasFDerivAt.comp x hinsert).fderiv

/-- Along the retained critical curve, the unknown-variable derivative of
the normalized system is the corresponding partial derivative of the actual
source critical system. -/
theorem spectralParametricCriticalPartial_canonical_zeroSlice_eventuallyEq_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∀ᶠ q in nhds source.parameter,
      spectralParametricCriticalPartial carrier
          ((q, 0), spectralCriticalVariableCurve source q) =
        fderiv ℝ (spectralActualCriticalMapAt source)
            (q, spectralCriticalVariableCurve source q) ∘L
          ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable := by
  let x₀ := spectralCriticalVariableValue source
  let baseJoint : ℝ × SpectralCriticalVariable :=
    (source.parameter, x₀)
  let baseFull : (ℝ × ℝ) × SpectralCriticalVariable :=
    ((source.parameter, 0), x₀)
  let F := spectralNormalizedCriticalMap carrier
  let G : ℝ × SpectralCriticalVariable →
      SpectralCriticalVariable :=
    fun z ↦ F ((z.1, 0), z.2)
  let H := spectralActualCriticalMapAt source
  let graphJoint : ℝ → ℝ × SpectralCriticalVariable :=
    fun q ↦ (q, spectralCriticalVariableCurve source q)
  let graphFull : ℝ → (ℝ × ℝ) × SpectralCriticalVariable :=
    fun q ↦ ((q, 0), spectralCriticalVariableCurve source q)
  have hparameter : Tendsto (fun q : ℝ ↦ q)
      (nhds source.parameter) (nhds source.parameter) := tendsto_id
  have hparameterZero : Tendsto (fun q : ℝ ↦ (q, (0 : ℝ)))
      (nhds source.parameter) (nhds (source.parameter, 0)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hcritical : Tendsto (spectralCriticalVariableCurve source)
      (nhds source.parameter) (nhds x₀) := by
    have h :=
      (spectralCriticalVariableCurve_analyticAt source).continuousAt.tendsto
    simpa [x₀] using h
  have hgraphJoint : Tendsto graphJoint (nhds source.parameter)
      (nhds baseJoint) := by
    simpa [graphJoint, baseJoint] using
      hparameter.prodMk_nhds hcritical
  have hgraphFull : Tendsto graphFull (nhds source.parameter)
      (nhds baseFull) := by
    simpa [graphFull, baseFull] using
      hparameterZero.prodMk_nhds hcritical
  have hFanalytic : AnalyticAt ℝ F baseFull := by
    simpa [F, baseFull, x₀] using
      spectralNormalizedCriticalMap_analyticAt carrier
  have hinsertAnalytic : AnalyticAt ℝ
      (fun z : ℝ × SpectralCriticalVariable ↦
        ((z.1, (0 : ℝ)), z.2))
      baseJoint :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have hGanalytic : AnalyticAt ℝ G baseJoint := by
    change AnalyticAt ℝ
      (F ∘ fun z : ℝ × SpectralCriticalVariable ↦
        ((z.1, (0 : ℝ)), z.2)) baseJoint
    exact hFanalytic.comp_of_eq hinsertAnalytic (by
      simp [baseJoint, baseFull, x₀])
  have hFGerm : G =ᶠ[nhds baseJoint] H := by
    simpa [G, F, H, baseJoint, x₀] using
      spectralNormalizedCriticalMap_joint_zeroSlice_eventuallyEq_actual
        carrier
  have hderivGerm : fderiv ℝ G =ᶠ[nhds baseJoint] fderiv ℝ H :=
    hFGerm.fderiv
  have hFAt := hgraphFull.eventually hFanalytic.eventually_analyticAt
  have hGAt := hgraphJoint.eventually hGanalytic.eventually_analyticAt
  have hderivAt := hgraphJoint.eventually hderivGerm
  filter_upwards [hFAt, hGAt, hderivAt] with q hFAt hGAt hderivAt
  let x := spectralCriticalVariableCurve source q
  have hFSlice := fderiv_prod_slice_eq_comp_inr
    F (q, (0 : ℝ)) x hFAt.differentiableAt
  have hGSlice := fderiv_prod_slice_eq_comp_inr
    G q x hGAt.differentiableAt
  have hslice : (fun y ↦ G (q, y)) =
      (fun y ↦ F ((q, 0), y)) := by rfl
  rw [hslice] at hGSlice
  change (fderiv ℝ F ((q, 0), x) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ)
        SpectralCriticalVariable) = _
  rw [← hFSlice, hGSlice, hderivAt]

/-! ## The concrete generic and reduced matrices -/

def spectralLeadingBlockJacobian
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) :
    Matrix ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3)
      ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) ℝ :=
  spectralGenericBlockJacobian
    (spectralLeadingKappa source q)
    (spectralLeadingP source q)
    (spectralLeadingQ source q)
    (spectralLeadingWeightedNormal source q)
    (spectralLeadingWeightedTangent source q)
    (spectralLeadingEll source q)
    (spectralLeadingD source q)

/-- The column-scaled critical Jacobian predicted by the source coefficients before the theta column operation. -/
def spectralLeadingScaledCriticalJacobian
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := spectralLeadingD source q
  let qlin := spectralLeadingQ source q
  let W := spectralLeadingWeightedTangent source q
  ![![spectralLeadingP source q,
      spectralLeadingWeightedNormal source q 0,
      spectralLeadingWeightedNormal source q 1],
    ![∑ j, D 0 j * qlin j, ∑ j, D 0 j * W j 0,
      ∑ j, D 0 j * W j 1],
    ![∑ j, D 1 j * qlin j, ∑ j, D 1 j * W j 0,
      ∑ j, D 1 j * W j 1]]

/-- The source theta matrix. -/
def spectralLeadingThetaMatrix
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  spectralGenericCriticalThetaMatrix
    (spectralLeadingKappa source q)
    (spectralLeadingP source q)
    (spectralLeadingQ source q)
    (spectralLeadingWeightedNormal source q)
    (spectralLeadingWeightedTangent source q)
    (spectralLeadingEll source q)
    (spectralLeadingD source q)

/-- The generic theta matrix is exactly the critical column operation used
in the Hopf crossing. -/
theorem spectralLeadingThetaMatrix_eq_criticalColumnTransform
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) :
    spectralLeadingThetaMatrix source q =
      let Jc := spectralLeadingScaledCriticalJacobian source q
      let kappa := spectralLeadingKappa source q
      let ell := spectralLeadingEll source q
      fun i j ↦ ![kappa * Jc i 0 + ell 0 * Jc i 1 + ell 1 * Jc i 2,
        Jc i 1, Jc i 2] j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralLeadingThetaMatrix,
      spectralLeadingScaledCriticalJacobian,
      spectralGenericCriticalThetaMatrix] <;>
    ring

theorem spectralParametricNormalizedKappa_canonical_zeroSlice_eventuallyEq_leading
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ spectralParametricNormalizedKappa source
      ((q, source.germ.recovery q), 0)) =ᶠ[nhds source.parameter]
        spectralLeadingKappa source := by
  filter_upwards [spectralParametricNormalizedDeltaValue_zero_eventually
    source] with q hdelta
  simp [spectralParametricNormalizedKappa,
    spectralLeadingKappa, hdelta]

theorem spectralParametricNormalizedEll_canonical_zeroSlice_eventuallyEq_leading
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (h : Fin 2) :
    (fun q ↦ spectralParametricNormalizedEll source
      ((q, source.germ.recovery q), 0) h) =ᶠ[nhds source.parameter]
        fun q ↦ spectralLeadingEll source q h := by
  have hroots :=
    spectralParametricExternalRoot_zeroSlice_eventuallyEq source
  have hdelta :=
    spectralParametricNormalizedDeltaValue_zero_eventually source
  filter_upwards [hroots, hdelta] with q hroots hdelta
  simp [spectralParametricNormalizedEll, spectralLeadingEll,
    scalarHopfEll, hroots, hdelta]

/-- Every source tangent coefficient remains differentiable in the recovery
variable along the retained critical curve. -/
theorem spectralLeadingTangent_slice_eventually_differentiable
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ q in nhds source.parameter, ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q) := by
  have hgraph : Tendsto (fun q ↦ (q, source.germ.recovery q))
      (nhds source.parameter)
      (nhds (source.parameter, source.germ.recovery source.parameter)) :=
    continuousAt_id.tendsto.prodMk_nhds source.recovery_analyticAt.continuousAt
  rw [Filter.eventually_all]
  intro g
  rw [Filter.eventually_all]
  intro j
  have hjoint := hgraph.eventually
    (source.tangent_analyticAt g j).eventually_analyticAt
  filter_upwards [hjoint] with q hjoint
  have hinsert : AnalyticAt ℝ (fun a : ℝ ↦ (q, a))
      (source.germ.recovery q) := analyticAt_const.prod analyticAt_id
  exact (hjoint.comp hinsert).differentiableAt

/-- Differentiation commutes with the fixed external factor functional;
this is the arbitrary-dimensional `D q_lin` entry of the linearization. -/
theorem spectralLeadingRate_hasDerivAt_D_mul_Q
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (h : Fin 2)
    (hdiff : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q)) :
    HasDerivAt (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h
        (source.germ.tangent q (source.germ.recovery q + t) g))
      (∑ j : Fin (r - 1), spectralLeadingD source q h j *
        spectralLeadingQ source q j) 0 := by
  let rate : ℝ → ℝ := fun t ↦
    ∑ g : Fin 2, source.germ.amplitude q g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h
        (source.germ.tangent q (source.germ.recovery q + t) g)
  let expanded : ℝ → ℝ := fun t ↦
    ∑ j : Fin (r - 1), spectralLeadingD source q h j *
      (∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q + t) g j)
  have hfun : rate = expanded := by
    funext t
    dsimp only [rate, expanded]
    calc
      (∑ g : Fin 2, source.germ.amplitude q g *
          scalarHopfDApply source.restart_ge_two source.germ.coreRoot
            source.germ.externalRoot source.C0 q h
            (source.germ.tangent q (source.germ.recovery q + t) g)) =
          ∑ g : Fin 2, source.germ.amplitude q g *
            (∑ j : Fin (r - 1), spectralLeadingD source q h j *
              source.germ.tangent q (source.germ.recovery q + t) g j) := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [scalarHopfDApply_eq_sum_basis]
        rfl
      _ = ∑ j : Fin (r - 1), spectralLeadingD source q h j *
          (∑ g : Fin 2, source.germ.amplitude q g *
            source.germ.tangent q (source.germ.recovery q + t) g j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro g hg
        ring
  have hinner (j : Fin (r - 1)) : HasDerivAt
      (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q + t) g j)
      (spectralLeadingQ source q j) 0 := by
    unfold spectralLeadingQ
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun g hg ↦ by
      have harg : DifferentiableAt ℝ
          (fun t : ℝ ↦ source.germ.recovery q + t) 0 :=
        by fun_prop
      have hout : DifferentiableAt ℝ
          (fun a ↦ source.germ.tangent q a g j)
          (source.germ.recovery q + 0) := by
        simpa only [add_zero] using hdiff g j
      have htangent : DifferentiableAt ℝ
          (fun t ↦ source.germ.tangent q
            (source.germ.recovery q + t) g j) 0 :=
        by
          have hcomp := hout.comp 0 harg
          change DifferentiableAt ℝ
            (fun t : ℝ ↦ source.germ.tangent q
              (source.germ.recovery q + t) g j) 0 at hcomp
          exact hcomp
      exact htangent.hasDerivAt.const_mul (source.germ.amplitude q g)
    change HasDerivAt
      (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q + t) g j)
      (∑ g : Fin 2, source.germ.amplitude q g *
        deriv (fun t ↦ source.germ.tangent q
          (source.germ.recovery q + t) g j) 0) 0 at hsum
    exact hsum
  have hexpanded : HasDerivAt expanded
      (∑ j : Fin (r - 1), spectralLeadingD source q h j *
        spectralLeadingQ source q j) 0 := by
    dsimp only [expanded]
    have hsum := HasDerivAt.sum
      (u := (Finset.univ : Finset (Fin (r - 1)))) fun j hj ↦
      (hinner j).const_mul (spectralLeadingD source q h j)
    have hfunction :
        (fun t ↦ ∑ j : Fin (r - 1), spectralLeadingD source q h j *
          (∑ g : Fin 2, source.germ.amplitude q g *
            source.germ.tangent q (source.germ.recovery q + t) g j)) =
        ∑ j : Fin (r - 1), fun t ↦ spectralLeadingD source q h j *
          (∑ g : Fin 2, source.germ.amplitude q g *
            source.germ.tangent q (source.germ.recovery q + t) g j) := by
      funext t
      simp
    rw [hfunction]
    exact hsum
  rw [show (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h
        (source.germ.tangent q (source.germ.recovery q + t) g)) = rate by rfl,
    hfun]
  exact hexpanded

theorem spectralLeadingRate_deriv_eq_D_mul_Q
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (h : Fin 2)
    (hdiff : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q)) :
    deriv (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h
        (source.germ.tangent q (source.germ.recovery q + t) g)) 0 =
      ∑ j : Fin (r - 1), spectralLeadingD source q h j *
        spectralLeadingQ source q j :=
  (spectralLeadingRate_hasDerivAt_D_mul_Q source q h hdiff).deriv

theorem spectralLeadingD_mul_weightedTangent
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (h g : Fin 2) :
    (∑ j : Fin (r - 1), spectralLeadingD source q h j *
      spectralLeadingWeightedTangent source q j g) =
      source.germ.amplitude q g *
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q h
          (source.germ.tangent q (source.germ.recovery q) g) := by
  rw [scalarHopfDApply_eq_sum_basis]
  unfold spectralLeadingD spectralLeadingWeightedTangent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Recovery-column derivative of the actual critical system. -/
theorem spectralActualCriticalPartial_recoveryColumn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ)
    (hactual : DifferentiableAt ℝ (spectralActualCriticalMapAt source)
      (q, spectralCriticalVariableCurve source q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q)) :
    (fderiv ℝ (spectralActualCriticalMapAt source)
        (q, spectralCriticalVariableCurve source q) ∘L
      ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable)
        (Pi.single (0 : Fin 3) 1) =
      ![spectralLeadingP source q,
        ∑ j : Fin (r - 1), spectralLeadingD source q 0 j *
          spectralLeadingQ source q j,
        ∑ j : Fin (r - 1), spectralLeadingD source q 1 j *
          spectralLeadingQ source q j] := by
  let H := spectralActualCriticalMapAt source
  let x := spectralCriticalVariableCurve source q
  let v : SpectralCriticalVariable := Pi.single (0 : Fin 3) 1
  let w : SpectralCriticalVariable :=
    ![spectralLeadingP source q,
      ∑ j : Fin (r - 1), spectralLeadingD source q 0 j *
        spectralLeadingQ source q j,
      ∑ j : Fin (r - 1), spectralLeadingD source q 1 j *
        spectralLeadingQ source q j]
  let line : ℝ → ℝ × SpectralCriticalVariable :=
    fun t ↦ (q, x + t • v)
  have hv : v = ![(1 : ℝ), 0, 0] := by
    funext i
    fin_cases i <;> simp [v]
  have hstate : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hline : HasDerivAt line ((0 : ℝ), v) 0 := by
    simpa [line] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := q)).prodMk hstate
  have hcomp : HasDerivAt (H ∘ line)
      (fderiv ℝ H (q, x) ((0 : ℝ), v)) 0 := by
    exact hactual.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by
      simp [line, x])
  have hnormalDiff : DifferentiableAt ℝ
      (fun t ↦ spectralLeadingNormalBalance source q
        (source.germ.recovery q + t)) 0 := by
    have hcoord := (hasDerivAt_pi.1 hcomp (0 : Fin 3)).differentiableAt
    simpa [H, line, x, hv, spectralActualCriticalMapAt,
      spectralCriticalVariableCurve,
      spectralLeadingNormalBalance, spectralCriticalAmplitudes,
      Fin.sum_univ_two] using hcoord
  have htarget : HasDerivAt (H ∘ line) w 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [H, line, x, hv, w, spectralActualCriticalMapAt,
        spectralCriticalVariableCurve,
        spectralLeadingP, spectralLeadingNormalBalance,
        spectralCriticalAmplitudes, Fin.sum_univ_two] using
          hnormalDiff.hasDerivAt
    · have hrate :=
        spectralLeadingRate_hasDerivAt_D_mul_Q
          source q 0 htangent
      simpa [H, line, x, hv, w, spectralActualCriticalMapAt,
        spectralCriticalVariableCurve,
        spectralCriticalAmplitudes, Fin.sum_univ_two] using
          hrate.sub_const 2
    · have hrate :=
        spectralLeadingRate_hasDerivAt_D_mul_Q
          source q 1 htangent
      simpa [H, line, x, hv, w, spectralActualCriticalMapAt,
        spectralCriticalVariableCurve,
        spectralCriticalAmplitudes, Fin.sum_univ_two] using
          hrate.sub_const 2
  have heq := hcomp.unique htarget
  simpa [H, x, v, w, ContinuousLinearMap.comp_apply] using heq

/-- Embed an external-amplitude index as column one or two of the critical
variable. -/
def spectralCriticalAmplitudeIndex (g : Fin 2) : Fin 3 :=
  ![(1 : Fin 3), 2] g

/-- Scaled external-amplitude columns of the actual critical system. -/
theorem spectralActualCriticalPartial_scaledAmplitudeColumn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (g : Fin 2)
    (hactual : DifferentiableAt ℝ (spectralActualCriticalMapAt source)
      (q, spectralCriticalVariableCurve source q)) :
    (fderiv ℝ (spectralActualCriticalMapAt source)
        (q, spectralCriticalVariableCurve source q) ∘L
      ContinuousLinearMap.inr ℝ ℝ SpectralCriticalVariable)
        (source.germ.amplitude q g •
          Pi.single (spectralCriticalAmplitudeIndex g) 1) =
      ![spectralLeadingWeightedNormal source q g,
        ∑ j : Fin (r - 1), spectralLeadingD source q 0 j *
          spectralLeadingWeightedTangent source q j g,
        ∑ j : Fin (r - 1), spectralLeadingD source q 1 j *
          spectralLeadingWeightedTangent source q j g] := by
  let H := spectralActualCriticalMapAt source
  let x := spectralCriticalVariableCurve source q
  let v : SpectralCriticalVariable :=
    source.germ.amplitude q g •
      Pi.single (spectralCriticalAmplitudeIndex g) 1
  let w : SpectralCriticalVariable :=
    ![spectralLeadingWeightedNormal source q g,
      ∑ j : Fin (r - 1), spectralLeadingD source q 0 j *
        spectralLeadingWeightedTangent source q j g,
      ∑ j : Fin (r - 1), spectralLeadingD source q 1 j *
        spectralLeadingWeightedTangent source q j g]
  let line : ℝ → ℝ × SpectralCriticalVariable :=
    fun t ↦ (q, x + t • v)
  have hv : v = ![0,
      if g = (0 : Fin 2) then source.germ.amplitude q g else 0,
      if g = (1 : Fin 2) then source.germ.amplitude q g else 0] := by
    funext i
    fin_cases i <;> fin_cases g <;>
      simp [v, spectralCriticalAmplitudeIndex]
  have hstate : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hline : HasDerivAt line ((0 : ℝ), v) 0 := by
    simpa [line] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := q)).prodMk hstate
  have hcomp : HasDerivAt (H ∘ line)
      (fderiv ℝ H (q, x) ((0 : ℝ), v)) 0 := by
    exact hactual.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by
      simp [line, x])
  have hformula : H ∘ line = fun t : ℝ ↦ H (q, x) + t • w := by
    funext t
    funext i
    fin_cases i
    · fin_cases g <;>
        simp [H, line, x, hv, w, spectralActualCriticalMapAt,
          spectralCriticalVariableCurve,
          spectralCriticalAmplitudes,
          spectralLeadingWeightedNormal,
          Fin.sum_univ_two] <;>
        ring
    · fin_cases g
      · simp [H, line, x, hv, w, spectralActualCriticalMapAt,
          spectralCriticalVariableCurve,
          spectralCriticalAmplitudes,
          Fin.sum_univ_two]
        rw [spectralLeadingD_mul_weightedTangent source q 0 0]
        ring
      · simp [H, line, x, hv, w, spectralActualCriticalMapAt,
          spectralCriticalVariableCurve,
          spectralCriticalAmplitudes,
          Fin.sum_univ_two]
        rw [spectralLeadingD_mul_weightedTangent source q 0 1]
        ring
    · fin_cases g
      · simp [H, line, x, hv, w, spectralActualCriticalMapAt,
          spectralCriticalVariableCurve,
          spectralCriticalAmplitudes,
          Fin.sum_univ_two]
        rw [spectralLeadingD_mul_weightedTangent source q 1 0]
        ring
      · simp [H, line, x, hv, w, spectralActualCriticalMapAt,
          spectralCriticalVariableCurve,
          spectralCriticalAmplitudes,
          Fin.sum_univ_two]
        rw [spectralLeadingD_mul_weightedTangent source q 1 1]
        ring
  have hsimple : HasDerivAt (fun t : ℝ ↦ H (q, x) + t • w) w 0 := by
    have h := ((hasDerivAt_id (x := (0 : ℝ))).smul_const w).const_add
      (H (q, x))
    change HasDerivAt (fun t : ℝ ↦ H (q, x) + t • w) (1 • w) 0 at h
    simpa using h
  rw [hformula] at hcomp
  have heq := hcomp.unique hsimple
  change (fderiv ℝ H (q, x)) ((0 : ℝ), v) = w
  exact heq

/-- On the canonical zero slice, the normalized column-scaled critical
Jacobian is eventually the coefficient matrix extracted from
the source system. -/
theorem spectralParametricScaledCriticalJacobian_canonical_zeroSlice_eventuallyEq_leading
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fun q ↦ spectralParametricScaledCriticalJacobian carrier
        ((q, 0), spectralCriticalVariableCurve source q)) =ᶠ[
      nhds source.parameter]
      spectralLeadingScaledCriticalJacobian source := by
  have hpartial :=
    spectralParametricCriticalPartial_canonical_zeroSlice_eventuallyEq_actual
      carrier
  have hactual :=
    spectralActualCriticalMapAt_canonicalCurve_eventually_differentiable
      carrier
  have htangent :=
    spectralLeadingTangent_slice_eventually_differentiable source
  filter_upwards [hpartial, hactual, htangent] with q hpartial hactual htangent
  ext i j
  simp only [spectralParametricScaledCriticalJacobian]
  rw [hpartial]
  fin_cases j
  · have hcolumn := spectralActualCriticalPartial_recoveryColumn
      source q hactual htangent
    have hentry := congrFun hcolumn i
    fin_cases i <;>
      simpa [spectralParametricScaledCriticalJacobian,
        spectralLeadingScaledCriticalJacobian,
        spectralCriticalVariableCurve,
        ContinuousLinearMap.comp_apply] using hentry
  · have hcolumn := spectralActualCriticalPartial_scaledAmplitudeColumn
      source q 0 hactual
    have hentry := congrFun hcolumn i
    fin_cases i <;>
      simpa [spectralParametricScaledCriticalJacobian,
        spectralLeadingScaledCriticalJacobian,
        spectralCriticalVariableCurve,
        spectralCriticalAmplitudeIndex,
        ContinuousLinearMap.comp_apply, mul_comm] using hentry
  · have hcolumn := spectralActualCriticalPartial_scaledAmplitudeColumn
      source q 1 hactual
    have hentry := congrFun hcolumn i
    fin_cases i <;>
      simpa [spectralParametricScaledCriticalJacobian,
        spectralLeadingScaledCriticalJacobian,
        spectralCriticalVariableCurve,
        spectralCriticalAmplitudeIndex,
        ContinuousLinearMap.comp_apply, mul_comm] using hentry

/-- Consequently, the normalized theta matrix itself is eventually the
source theta matrix along the canonical zero slice. -/
theorem spectralParametricCriticalThetaMatrix_canonical_zeroSlice_eventuallyEq_leading
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fun q ↦ spectralParametricCriticalThetaMatrix carrier
        ((q, 0), spectralCriticalVariableCurve source q)) =ᶠ[
      nhds source.parameter]
      spectralLeadingThetaMatrix source := by
  have hJ :=
    spectralParametricScaledCriticalJacobian_canonical_zeroSlice_eventuallyEq_leading
      carrier
  have hkappa :=
    spectralParametricNormalizedKappa_canonical_zeroSlice_eventuallyEq_leading
      source
  have hell0 :=
    spectralParametricNormalizedEll_canonical_zeroSlice_eventuallyEq_leading
      source 0
  have hell1 :=
    spectralParametricNormalizedEll_canonical_zeroSlice_eventuallyEq_leading
      source 1
  filter_upwards [hJ, hkappa, hell0, hell1] with q hJ hkappa hell0 hell1
  rw [spectralLeadingThetaMatrix_eq_criticalColumnTransform]
  simp only [spectralParametricCriticalThetaMatrix]
  rw [hJ]
  ext i j
  fin_cases j <;>
    simp [spectralCriticalQAE, spectralCriticalVariableCurve,
      hkappa, hell0, hell1]

end

end ProofProject
