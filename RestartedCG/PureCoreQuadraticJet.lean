module

public import RestartedCG.PureCoreQuadraticJetStatement
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

theorem pureCoreQuadraticJet : PureCoreQuadraticJet := by
  intro f R b d hR hEq
  have hRD₀ : DifferentiableAt ℝ (deriv R) 0 := hR.deriv.differentiableAt
  have hD : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ R t :=
    hR.eventually_analyticAt.mono fun t ht ↦ ht.differentiableAt
  have hLocal : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ x in 𝓝 t, f x = b + d*x + x^2*R x := by
    obtain ⟨S,hS,hOpen,hZero⟩ := eventually_nhds_iff.mp hEq
    filter_upwards [hOpen.mem_nhds hZero] with t ht
    have hSt : ∀ᶠ x in 𝓝 t, x ∈ S := hOpen.mem_nhds ht
    exact hSt.mono hS
  have hDerivEq : (deriv f) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ d + 2*t*R t + t^2*deriv R t) := by
    filter_upwards [hLocal,hD] with t ht hDt
    have hLin := ((hasDerivAt_id t).const_mul d).const_add b
    have hQuad := ((hasDerivAt_id t).pow 2).mul hDt.hasDerivAt
    change HasDerivAt (fun x : ℝ ↦ x^2*R x) _ t at hQuad
    have ha : HasDerivAt (fun x : ℝ ↦ b + d*x + x^2*R x) _ t := HasDerivAt.add hLin hQuad
    have h := ha.congr_of_eventuallyEq ht
    rw [h.deriv]
    simp only [id_eq,Pi.pow_apply]
    ring
  have hLinear := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul
    hR.differentiableAt.hasDerivAt).const_add d
  change HasDerivAt (fun t : ℝ ↦ d + 2*t*R t) _ 0 at hLinear
  have hQuad := ((hasDerivAt_id (0 : ℝ)).pow 2).mul hRD₀.hasDerivAt
  change HasDerivAt (fun t : ℝ ↦ t^2*deriv R t) _ 0 at hQuad
  have ha : HasDerivAt (fun t : ℝ ↦ d + 2*t*R t + t^2*deriv R t) _ 0 := HasDerivAt.add hLinear hQuad
  have h := ha.congr_of_eventuallyEq hDerivEq
  norm_num [id_eq, Pi.pow_apply] at h
  simpa using h

end RestartedCG
