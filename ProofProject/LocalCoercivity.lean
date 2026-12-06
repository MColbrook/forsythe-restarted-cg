module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section


/-!
# Local coercivity from an injective derivative

An injective derivative on a finite-dimensional domain controls displacement
from below.  This is the analytic wrapper needed when an exact linearized
normal calculation is converted into a local chord estimate.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near the base point, a map with injective Fréchet derivative expands
radial displacement by a fixed positive factor. -/
theorem HasFDerivAt.exists_eventually_norm_sub_lower_bound
    {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in nhds x,
      c * ‖y - x‖ ≤ ‖f y - f x‖ := by
  have hinjLinear : Function.Injective (f' : E →ₗ[ℝ] F) := hinj
  obtain ⟨K, hKpos, hanti⟩ :=
    ((f' : E →ₗ[ℝ] F).injective_iff_antilipschitz.mp hinjLinear)
  obtain ⟨a, ha, haMap⟩ :=
    (antilipschitzWith_iff_exists_mul_le_norm.mp ⟨K, hanti⟩)
  have hhalf : 0 < a / 2 := half_pos ha
  refine ⟨a / 2, hhalf, ?_⟩
  have hrem : ∀ᶠ y in nhds x,
      ‖f y - f x - f' (y - x)‖ ≤ (a / 2) * ‖y - x‖ :=
    hf.isLittleO.bound hhalf
  filter_upwards [hrem] with y hy
  have hlinear : a * ‖y - x‖ ≤ ‖f' (y - x)‖ := haMap (y - x)
  have htriangle : ‖f' (y - x)‖ ≤
      ‖f y - f x‖ + ‖f y - f x - f' (y - x)‖ := by
    calc
      ‖f' (y - x)‖ =
          ‖(f y - f x) - (f y - f x - f' (y - x))‖ := by
        congr 1
        abel
      _ ≤ ‖f y - f x‖ + ‖f y - f x - f' (y - x)‖ :=
        norm_sub_le _ _
  nlinarith [norm_nonneg (f y - f x), norm_nonneg (y - x)]

end

end ProofProject
