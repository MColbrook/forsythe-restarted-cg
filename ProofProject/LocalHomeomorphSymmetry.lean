module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section


/-!
# Transporting a local symmetry through an inverse chart

This is the small topological argument used by both signed-amplitude
reflections.  If a local homeomorphism intertwines two reflections, then its
local inverse intertwines them on a (possibly smaller) neighbourhood.
-/

namespace ProofProject

open Filter

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- An eventually commuting source/target symmetry passes through the total
inverse associated with an `OpenPartialHomeomorph`. -/
theorem eventually_openPartialHomeomorph_symm_commutes
    (e : OpenPartialHomeomorph S T) {s₀ : S} {t₀ : T}
    {sourceReflect : S → S} {targetReflect : T → T}
    (hs₀ : s₀ ∈ e.source) (het₀ : e s₀ = t₀)
    (hinv : Tendsto e.symm (nhds t₀) (nhds s₀))
    (hreflect : Tendsto sourceReflect (nhds s₀) (nhds s₀))
    (hcommute :
      (fun s ↦ e (sourceReflect s)) =ᶠ[nhds s₀]
        (fun s ↦ targetReflect (e s))) :
    (fun t ↦ e.symm (targetReflect t)) =ᶠ[nhds t₀]
      (fun t ↦ sourceReflect (e.symm t)) := by
  have ht₀ : t₀ ∈ e.target := by
    rw [← het₀]
    exact e.map_source hs₀
  have ht : ∀ᶠ t in nhds t₀, t ∈ e.target :=
    e.open_target.mem_nhds ht₀
  have hrs : ∀ᶠ t in nhds t₀, sourceReflect (e.symm t) ∈ e.source :=
    (hreflect.comp hinv) (e.open_source.mem_nhds hs₀)
  have hc := hinv.eventually hcommute
  filter_upwards [ht, hrs, hc] with t ht hrs hc
  have hright : e (e.symm t) = t := e.right_inv ht
  have heq : e (sourceReflect (e.symm t)) = targetReflect t := by
    rw [hc, hright]
  calc
    e.symm (targetReflect t) =
        e.symm (e (sourceReflect (e.symm t))) := congrArg e.symm heq.symm
    _ = sourceReflect (e.symm t) := e.left_inv hrs

end ProofProject
