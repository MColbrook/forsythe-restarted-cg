module

public import ProofProject.TwoRestartFactorCoordinateJointAnalyticity
public import ProofProject.TwoRestartFactorCoordinateJacobian

@[expose] public section


/-!
# One parameter-dependent arbitrary-restart factor chart

The chart varies with the current spectral parameter. We therefore
invert the bundled map `(q,c) ↦ (q, Φ_q(c))`. Its derivative is block
triangular: the parameter component is the identity and the state block is
the fixed-parameter factor-coordinate equivalence.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

abbrev twoRestartPhaseBase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    TwoRestartParameterCoefficientState r :=
  (source.parameter,
    twoRestartPhaseCoefficientBase source source.parameter
      (source.germ.recovery source.parameter))

set_option maxHeartbeats 1600000 in
/-- The derivative of the bundled current-parameter factor map is injective
at the source fixed sheet. -/
theorem twoRestartPhaseCoordinateJointMap_fderiv_injective_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    Function.Injective
      (fderiv ℝ (twoRestartPhaseCoordinateJointMap source)
        (twoRestartPhaseBase source)) := by
  let q₀ := source.parameter
  let a₀ := source.germ.recovery q₀
  let c₀ := twoRestartPhaseCoefficientBase source q₀ a₀
  let p : TwoRestartParameterCoefficientState r := (q₀, c₀)
  let L := fderiv ℝ (twoRestartPhaseCoordinateJointMap source) p
  change Function.Injective L
  have hdetQ := twoRestartPhasePartner_base_det_ne_zero source
  have hjointAnalytic : AnalyticAt ℝ
      (twoRestartPhaseCoordinateJointMap source) p := by
    simpa [p, q₀, a₀, c₀, twoRestartPhaseBase] using
      twoRestartPhaseCoordinateJointMap_analyticAt_base source
  have hjoint : HasFDerivAt
      (twoRestartPhaseCoordinateJointMap source) L p :=
    hjointAnalytic.differentiableAt.hasFDerivAt
  have hfirst :
      (ContinuousLinearMap.fst ℝ ℝ
        (TwoRestartPhaseCoefficientState r)).comp L =
        ContinuousLinearMap.fst ℝ ℝ
          (TwoRestartPhaseCoefficientState r) := by
    have hleft := hjoint.fst
    have hright : HasFDerivAt
        (fun z : TwoRestartParameterCoefficientState r ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ
          (TwoRestartPhaseCoefficientState r)) p :=
      hasFDerivAt_fst
    change HasFDerivAt
      (fun z : TwoRestartParameterCoefficientState r ↦ z.1)
      ((ContinuousLinearMap.fst ℝ ℝ
        (TwoRestartPhaseCoefficientState r)).comp L) p at hleft
    exact hleft.unique hright
  have hinsert : HasFDerivAt
      (fun c : TwoRestartPhaseCoefficientState r ↦ (q₀, c))
      (ContinuousLinearMap.inr ℝ ℝ
        (TwoRestartPhaseCoefficientState r)) c₀ :=
    (hasFDerivAt_const (x := c₀) (c := q₀)).prodMk
      (hasFDerivAt_id c₀)
  have hsliceJoint : HasFDerivAt
      (fun c : TwoRestartPhaseCoefficientState r ↦
        twoRestartPhaseCoordinateJointMap source (q₀, c))
      (L.comp (ContinuousLinearMap.inr ℝ ℝ
        (TwoRestartPhaseCoefficientState r))) c₀ := by
    have hp : (q₀, c₀) = p := rfl
    exact (hp ▸ hjoint).comp c₀ hinsert
  have hslice := hsliceJoint.snd
  have hcoordinate : HasFDerivAt
      (twoRestartPhaseCoordinateMap source q₀)
      (twoRestartPhaseCoordinateLinearEquiv
        source source.parameter_mem a₀ hcoprime hdetQ :
          TwoRestartPhaseCoefficientState r →L[ℝ]
            TwoRestartPhaseFactorState r) c₀ := by
    simpa [q₀, a₀, c₀] using
      hasFDerivAt_twoRestartPhaseCoordinateMap_equiv_base
        source source.parameter_mem a₀ hcoprime hdetQ
  have hstate :
      (ContinuousLinearMap.snd ℝ ℝ
        (TwoRestartPhaseFactorState r)).comp
          (L.comp (ContinuousLinearMap.inr ℝ ℝ
            (TwoRestartPhaseCoefficientState r))) =
        (twoRestartPhaseCoordinateLinearEquiv
          source source.parameter_mem a₀ hcoprime hdetQ :
            TwoRestartPhaseCoefficientState r →L[ℝ]
              TwoRestartPhaseFactorState r) := by
    change HasFDerivAt (twoRestartPhaseCoordinateMap source q₀)
      ((ContinuousLinearMap.snd ℝ ℝ
        (TwoRestartPhaseFactorState r)).comp
          (L.comp (ContinuousLinearMap.inr ℝ ℝ
            (TwoRestartPhaseCoefficientState r)))) c₀ at hslice
    exact hslice.unique hcoordinate
  intro v w hvw
  let z := v - w
  have hzL : L z = 0 := by
    dsimp only [z]
    rw [map_sub, hvw, sub_self]
  have hzfirst : z.1 = 0 := by
    have happ := congrArg
      (fun T : TwoRestartParameterCoefficientState r →L[ℝ] ℝ ↦ T z)
      hfirst
    simpa [ContinuousLinearMap.comp_apply, hzL] using happ.symm
  have hzinr :
      (ContinuousLinearMap.inr ℝ ℝ
        (TwoRestartPhaseCoefficientState r)) z.2 = z := by
    apply Prod.ext
    · simpa using hzfirst.symm
    · rfl
  have hzstate :
      (twoRestartPhaseCoordinateLinearEquiv
        source source.parameter_mem a₀ hcoprime hdetQ) z.2 = 0 := by
    have happ := congrArg
      (fun T : TwoRestartPhaseCoefficientState r →L[ℝ]
          TwoRestartPhaseFactorState r ↦ T z.2) hstate
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hzinr, hzL] at happ
    exact happ.symm
  have hzsecond : z.2 = 0 :=
    (twoRestartPhaseCoordinateLinearEquiv
      source source.parameter_mem a₀ hcoprime hdetQ).injective
      (by simpa using hzstate)
  have hz : z = 0 := by
    apply Prod.ext
    · simpa using hzfirst
    · simpa using hzsecond
  exact sub_eq_zero.mp hz

/-- The joint derivative, promoted to a continuous linear equivalence. -/
noncomputable def twoRestartPhaseCoordinateJointLinearEquiv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    TwoRestartParameterCoefficientState r ≃L[ℝ]
      TwoRestartParameterCoefficientState r := by
  let L := fderiv ℝ (twoRestartPhaseCoordinateJointMap source)
    (twoRestartPhaseBase source)
  have hinj : Function.Injective L :=
    twoRestartPhaseCoordinateJointMap_fderiv_injective_base
      source hcoprime
  have hsurj : Function.Surjective L :=
    L.toLinearMap.surjective_of_injective hinj
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)

theorem twoRestartPhaseCoordinateJointLinearEquiv_toContinuousLinearMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    (twoRestartPhaseCoordinateJointLinearEquiv source hcoprime :
      TwoRestartParameterCoefficientState r →L[ℝ]
        TwoRestartParameterCoefficientState r) =
      fderiv ℝ (twoRestartPhaseCoordinateJointMap source)
        (twoRestartPhaseBase source) := by
  rfl

theorem hasFDerivAt_twoRestartPhaseCoordinateJointMap_equiv_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    HasFDerivAt (twoRestartPhaseCoordinateJointMap source)
      (twoRestartPhaseCoordinateJointLinearEquiv source hcoprime :
        TwoRestartParameterCoefficientState r →L[ℝ]
          TwoRestartParameterCoefficientState r)
      (twoRestartPhaseBase source) := by
  rw [twoRestartPhaseCoordinateJointLinearEquiv_toContinuousLinearMap
    source hcoprime]
  have hanalytic :=
    twoRestartPhaseCoordinateJointMap_analyticAt_base source
  exact hanalytic.differentiableAt.hasFDerivAt

/-- A single inverse-function chart using the current value of `q`. -/
noncomputable def twoRestartPhaseCoordinateJointHomeomorph
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    OpenPartialHomeomorph (TwoRestartParameterCoefficientState r)
      (TwoRestartParameterCoefficientState r) := by
  let hdiff : ContDiffAt ℝ ⊤
      (twoRestartPhaseCoordinateJointMap source) (twoRestartPhaseBase source) :=
    (twoRestartPhaseCoordinateJointMap_analyticAt_base source).contDiffAt
  let hderiv :=
    hasFDerivAt_twoRestartPhaseCoordinateJointMap_equiv_base
      source hcoprime
  exact hdiff.toOpenPartialHomeomorph
    (twoRestartPhaseCoordinateJointMap source) hderiv (by simp)

theorem twoRestartPhaseCoordinateJointBase_mem_source
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    twoRestartPhaseBase source ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source := by
  let hdiff : ContDiffAt ℝ ⊤
      (twoRestartPhaseCoordinateJointMap source) (twoRestartPhaseBase source) :=
    (twoRestartPhaseCoordinateJointMap_analyticAt_base source).contDiffAt
  let hderiv :=
    hasFDerivAt_twoRestartPhaseCoordinateJointMap_equiv_base
      source hcoprime
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

theorem twoRestartPhaseCoordinateJointHomeomorph_coe
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    (twoRestartPhaseCoordinateJointHomeomorph source hcoprime :
      TwoRestartParameterCoefficientState r →
        TwoRestartParameterCoefficientState r) =
      twoRestartPhaseCoordinateJointMap source := by
  let hdiff : ContDiffAt ℝ ⊤
      (twoRestartPhaseCoordinateJointMap source) (twoRestartPhaseBase source) :=
    (twoRestartPhaseCoordinateJointMap_analyticAt_base source).contDiffAt
  let hderiv :=
    hasFDerivAt_twoRestartPhaseCoordinateJointMap_equiv_base
      source hcoprime
  exact hdiff.toOpenPartialHomeomorph_coe hderiv (by simp)

/-- The inverse joint chart preserves the spectral parameter wherever its
right-inverse law is available. -/
theorem twoRestartPhaseCoordinateJointHomeomorph_symm_parameter
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {y : TwoRestartParameterCoefficientState r}
    (hy : y ∈ (twoRestartPhaseCoordinateJointHomeomorph
      source hcoprime).target) :
    ((twoRestartPhaseCoordinateJointHomeomorph
      source hcoprime).symm y).1 = y.1 := by
  have hright := (twoRestartPhaseCoordinateJointHomeomorph
    source hcoprime).right_inv hy
  rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at hright
  have hfirst := congrArg
    (fun p : TwoRestartParameterCoefficientState r ↦ p.1) hright
  simpa only [twoRestartPhaseCoordinateJointMap] using hfirst

/-- The selected joint inverse is analytic at the image fixed
sheet. -/
theorem twoRestartPhaseCoordinateJointHomeomorph_symm_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter)) :
    AnalyticAt ℝ
      (twoRestartPhaseCoordinateJointHomeomorph source hcoprime).symm
      (twoRestartPhaseCoordinateJointMap source (twoRestartPhaseBase source)) := by
  let e := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
  let p : TwoRestartParameterCoefficientState r := twoRestartPhaseBase source
  have hp : p ∈ e.source := by
    simpa only [e, p] using
      twoRestartPhaseCoordinateJointBase_mem_source source hcoprime
  have hanalytic : AnalyticAt ℝ e p := by
    change AnalyticAt ℝ (twoRestartPhaseCoordinateJointMap source) p
    simpa only [p] using
      twoRestartPhaseCoordinateJointMap_analyticAt_base source
  have hfderiv : fderiv ℝ e p =
      (twoRestartPhaseCoordinateJointLinearEquiv source hcoprime :
        TwoRestartParameterCoefficientState r →L[ℝ]
          TwoRestartParameterCoefficientState r) := by
    change fderiv ℝ (twoRestartPhaseCoordinateJointMap source) p = _
    simpa only [p] using
      (twoRestartPhaseCoordinateJointLinearEquiv_toContinuousLinearMap
        source hcoprime).symm
  have hinv := e.analyticAt_symm' hp hanalytic hfderiv
  have heq : e p = twoRestartPhaseCoordinateJointMap source p := by
    rw [twoRestartPhaseCoordinateJointHomeomorph_coe]
  rw [heq] at hinv
  simpa only [e, p] using hinv

end

end ProofProject
