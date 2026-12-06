module
public import Krylov.ShadowFlowProfiles

@[expose] public section
noncomputable section
namespace KrylovAnalysis.FlowComparison
open Set ProofProject MeasureTheory intervalIntegral
open scoped unitInterval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A translated and rescaled segment of any integral curve is an exact
Picard profile for the same vector field, for real times of either sign. -/
theorem referenceProfile (f : E → E) (hf : Continuous f) (γ : ℝ → E)
    (ode : ∀ t,HasDerivAt γ (f (γ t)) t) (φ h : ℝ) :
    ∃ y : C(UnitTime,E),Profile f h (γ φ) y ∧ y 1=γ (φ+h) := by
  let g := fun t : ℝ => γ (φ+h*t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (ode t).continuousAt
  have gc : Continuous g := hc.comp (by fun_prop)
  have gd (t : ℝ) : HasDerivAt g (h • f (g t)) t := by
    have aff : HasDerivAt (fun u : ℝ => φ+h*u) h t := by
      simpa using (((hasDerivAt_id t).const_mul h).const_add φ)
    simpa only [g,Function.comp_def] using (ode (φ+h*t)).scomp t aff
  let y : C(UnitTime,E) := ⟨fun t => g t.1,gc.comp continuous_subtype_val⟩
  refine ⟨y,?_,by simp [y,g]⟩
  intro t
  have ii : IntervalIntegrable (fun u : ℝ => h • f (g u)) volume 0 t.val := ((continuous_const.smul (hf.comp gc)) :
    Continuous (fun u : ℝ => h • f (g u))).intervalIntegrable 0 t.val
  have ftc : (∫ u in (0:ℝ)..t.val,h • f (g u)) = g t.val-g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => gd u) ii
  have rew : (∫ u in (0:ℝ)..t.val,f (extendUnitCurve y u)) =
      ∫ u in (0:ℝ)..t.val,f (g u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have ui : u ∈ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le t.2.1] at hu
      exact ⟨hu.1,hu.2.trans t.2.2⟩
    exact congrArg f (restrict_extend y u ui)
  rw [rew,←intervalIntegral.integral_smul,ftc]
  change g t.val = γ φ + (g t.val-g 0)
  have z : g 0=γ φ := by simp [g]
  rw [z]
  abel

theorem reference_endpoint (f : E → E) (fd : ContDiff ℝ 2 f) (γ : ℝ → E)
    (ode : ∀ t,HasDerivAt γ (f (γ t)) t) (φ h : ℝ) :
    endpoint f (h,γ φ)=γ (φ+h) := by
  obtain ⟨_,hp,he⟩ := referenceProfile f fd.continuous γ ode φ h
  exact (endpoint_of_profile fd hp).trans he

#print axioms reference_endpoint
end KrylovAnalysis.FlowComparison
