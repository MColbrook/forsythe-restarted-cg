module

public import ProofProject.ImplicitZeroBranch

@[expose] public section


/-!
# Smooth parameterized state derivatives

For a jointly smooth map `G(q,x)`, the family of state derivatives
`D_x G(q,0)` is one derivative less smooth in `q`.  This small wrapper keeps
that routine calculus out of the Hopf assembly.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- State derivative at zero for a one-parameter family. -/
def parameterizedStateFDeriv (G : ℝ × E → F) (q : ℝ) : E →L[ℝ] F :=
  fderiv ℝ (fun x : E => G (q, x)) 0

/-- The state derivative is the full derivative composed with insertion in
the state coordinate. -/
theorem parameterizedStateFDeriv_eq_comp
    (G : ℝ × E → F) (q : ℝ)
    (hG : DifferentiableAt ℝ G (q, 0)) :
    parameterizedStateFDeriv G q =
      fderiv ℝ G (q, 0) ∘L ContinuousLinearMap.inr ℝ ℝ E := by
  have hinsert : HasFDerivAt (fun x : E => ((q : ℝ), x))
      (ContinuousLinearMap.inr ℝ ℝ E) 0 :=
    (hasFDerivAt_const (x := (0 : E)) (c := q)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
  exact (hG.hasFDerivAt.comp (0 : E) hinsert).fderiv

/-- A jointly `C²` family has a `C¹` family of state derivatives. -/
theorem parameterizedStateFDeriv_contDiff_one
    (G : ℝ × E → F) (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 1 (parameterizedStateFDeriv G) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ G) :=
    hG.fderiv_right (m := 1) (by norm_num)
  have hinsert : ContDiff ℝ 1 (fun q : ℝ => (q, (0 : E))) := by
    fun_prop
  have hpre : ContDiff ℝ 1
      (fun q : ℝ => fderiv ℝ G (q, (0 : E))) :=
    hfd.comp hinsert
  have hpost : ContDiff ℝ 1
      (fun _q : ℝ => ContinuousLinearMap.inr ℝ ℝ E) :=
    contDiff_const
  have hcomp : ContDiff ℝ 1
      (fun q : ℝ =>
        fderiv ℝ G (q, (0 : E)) ∘L ContinuousLinearMap.inr ℝ ℝ E) :=
    hpre.clm_comp hpost
  have heq : parameterizedStateFDeriv G =
      fun q : ℝ =>
        fderiv ℝ G (q, (0 : E)) ∘L ContinuousLinearMap.inr ℝ ℝ E := by
    funext q
    exact parameterizedStateFDeriv_eq_comp G q
      (hG.differentiable (by norm_num) (q, 0))
  rw [heq]
  exact hcomp

/-- Equality of two joint germs gives equality of their state-derivative
families for every sufficiently nearby parameter. -/
theorem eventuallyEq_parameterizedStateFDeriv_of_eventuallyEq
    (G H : ℝ × E → F)
    (hGH : G =ᶠ[nhds ((0 : ℝ), (0 : E))] H) :
    parameterizedStateFDeriv G =ᶠ[nhds 0]
      parameterizedStateFDeriv H := by
  change {p : ℝ × E | G p = H p} ∈ nhds ((0 : ℝ), (0 : E)) at hGH
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hGH
  filter_upwards [hU] with q hq
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hV] with x hx
  exact hUV ⟨hq, hx⟩

end

end ProofProject
