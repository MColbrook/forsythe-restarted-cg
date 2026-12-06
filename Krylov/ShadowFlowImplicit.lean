module
public import Krylov.ShadowFlowProfiles
public import Krylov.ShadowVariableVolterra
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Filter ProofProject ContinuousMap
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def picard (f : E → E) (fc : Continuous f) (v : (ℝ×E)×C(UnitTime,E)) : C(UnitTime,E) :=
  v.2 - ContinuousMap.const UnitTime v.1.2 -
    v.1.1 • continuousCurvePrimitive (continuousMapSuperposition (K:=UnitTime) f fc v.2)

private theorem residual_zero_iff {f : E → E} (fc : Continuous f) (w : ℝ×E) (y : C(UnitTime,E)) :
    picard f fc (w,y)=0 ↔ Profile f w.1 w.2 y := by
  constructor
  · intro h t
    have ht := congrArg (fun y : C(UnitTime,E) => y t) h
    change y t-w.2-w.1 • (∫ u in (0:ℝ)..t.1, f (extendUnitCurve y u))=0 at ht
    exact sub_eq_zero.mp ht |> fun he => by rw [←he]; abel
  · intro h
    ext t
    change y t-w.2-w.1 • (∫ u in (0:ℝ)..t.1, f (extendUnitCurve y u))=0
    rw [h t]; abel

private theorem picard_smooth {f : E → E} (fd : ContDiff ℝ 2 f) : ContDiff ℝ 2 (picard f fd.continuous) := by
  have constC : ContDiff ℝ 2 (ContinuousMap.const UnitTime : E → C(UnitTime,E)) := (ContinuousLinearMap.const ℝ UnitTime : E →L[ℝ] C(UnitTime,E)).contDiff
  exact (contDiff_snd.sub (constC.comp (contDiff_snd.comp contDiff_fst))).sub
    ((contDiff_fst.comp contDiff_fst).smul ((continuousCurvePrimitive (E:=E)).contDiff.comp
      ((contDiff_two_continuousMapSuperposition (K:=UnitTime) f fd).comp contDiff_snd)))

private theorem picard_invertible {f : E → E} (fd : ContDiff ℝ 2 f) (w : ℝ×E) (y : C(UnitTime,E)) :
    (fderiv ℝ (picard f fd.continuous) (w,y) ∘L ContinuousLinearMap.inr ℝ (ℝ×E) C(UnitTime,E)).IsInvertible := by
  have f1 : ContDiff ℝ 1 f := fd.of_le (by norm_num)
  let D := continuousMapSuperpositionFDeriv f f1 y
  have nonlin := (continuousCurvePrimitive (E:=E)).hasFDerivAt.comp y (hasFDerivAt_continuousMapSuperposition f f1 y)
  have blockDer : HasFDerivAt (fun z => picard f fd.continuous (w,z))
      (1-w.1 • (continuousCurvePrimitive.comp D)) y := by
    exact ((hasFDerivAt_id y).sub_const (ContinuousMap.const UnitTime w.2)).sub (nonlin.const_smul w.1)
  have insert : HasFDerivAt (fun z : C(UnitTime,E) => (w,z))
      (ContinuousLinearMap.inr ℝ (ℝ×E) C(UnitTime,E)) y :=
    (hasFDerivAt_const (c:=w) y).prodMk (hasFDerivAt_id y)
  have full := (picard_smooth fd).differentiable (by norm_num) (w,y)
  have eq := (full.hasFDerivAt.comp y insert).unique blockDer
  rw [eq]
  exact VariableVolterra.invertible (continuousMapFDerivCurve f f1 y) w.1

/-- Every solution on a finite interval yields a smooth endpoint on an open
neighborhood of its initial point and its (possibly signed) elapsed time. -/
theorem profile_germ {f : E → E} (fd : ContDiff ℝ 2 f) (w : ℝ×E) (y : C(UnitTime,E))
    (hy : Profile f w.1 w.2 y) :
    ContDiffAt ℝ 2 (endpoint f) w ∧ ∀ᶠ v in 𝓝 w,existsProfile f v := by
  let R := picard f fd.continuous
  have hd : ContDiffAt ℝ 2 R (w,y) := (picard_smooth fd).contDiffAt
  have inv := picard_invertible fd w y
  let branch := hd.implicitFunction (by norm_num) inv
  have rz : R (w,y)=0 := (residual_zero_iff fd.continuous w y).mpr hy
  have branch_eq := hd.eventually_apply_implicitFunction (by norm_num) inv
  have sol : ∀ᶠ v in 𝓝 w,Profile f v.1 v.2 (branch v) := by
    filter_upwards [branch_eq] with v hv
    exact (residual_zero_iff fd.continuous v (branch v)).mp (hv.trans rz)
  refine ⟨?_,sol.mono (fun v hv => ⟨branch v,hv⟩)⟩
  have de := (shortStepEndpointEvaluation (E:=E)).contDiff.contDiffAt.comp w
    (hd.contDiffAt_implicitFunction (by norm_num) inv)
  apply de.congr_of_eventuallyEq
  filter_upwards [sol] with v hv
  exact endpoint_of_profile fd hv

end KrylovAnalysis.FlowComparison
