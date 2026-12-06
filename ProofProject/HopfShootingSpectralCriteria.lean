module

public import ProofProject.HopfShootingBlockInvertibility
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

@[expose] public section


/-!
# Reusable spectral criteria for Hopf shooting

This module turns the two abstract hypotheses of the Hopf shooting block
lemma into the exact finite-dimensional statements that arise from a Hopf
eigenspace computation.  Inner-product gauges separate any certified
two-plane containing the fixed space.  A pair of left annihilators reduces
parameter transversality to injectivity of a two-dimensional map.
-/

namespace ProofProject

noncomputable section

open scoped InnerProductSpace

variable {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every fixed vector of `R` lies in the span of `u,v`, then inner
products against `u,v` separate the fixed space.  No orthogonality or
normalization of the spanning pair is needed. -/
theorem hopfGaugesSeparateFixedSpace_inner_of_le_span_pair
    (R : E →L[ℝ] E) (u v : E)
    (hfixed : ∀ z : E, (R - 1) z = 0 →
      z ∈ Submodule.span ℝ ({u, v} : Set E)) :
    HopfGaugesSeparateFixedSpace R (innerSL ℝ u) (innerSL ℝ v) := by
  intro z hz hzu hzv
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hfixed z hz)
  change ⟪u, z⟫_ℝ = 0 at hzu
  change ⟪v, z⟫_ℝ = 0 at hzv
  have hinner : ⟪z, z⟫_ℝ = 0 := by
    nth_rewrite 1 [← hab]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_id_of_comm]
    rw [hzu, hzv, mul_zero, mul_zero, add_zero]
  exact inner_self_eq_zero.mp hinner

/-- A two-dimensional left test which annihilates the range of `R-I`
reduces parameter transversality to ordinary injectivity after testing. -/
theorem hopfParameterColumnsTransverse_of_dualPair
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (ψ : E →L[ℝ] (ℝ × ℝ))
    (hann : ∀ z : E, ψ ((R - 1) z) = 0)
    (hinj : Function.Injective (ψ.comp K)) :
    HopfParameterColumnsTransverse R K := by
  intro p hp
  obtain ⟨z, hz⟩ := hp
  apply hinj
  change ψ (K p) = ψ (K 0)
  rw [← hz, map_zero]
  simpa using hann z

/-- Componentwise form of the preceding criterion, convenient when the two
left annihilators are supplied separately by the spectral calculation. -/
theorem hopfParameterColumnsTransverse_of_two_annihilators
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (ψ₁ ψ₂ : E →L[ℝ] ℝ)
    (hann₁ : ∀ z : E, ψ₁ ((R - 1) z) = 0)
    (hann₂ : ∀ z : E, ψ₂ ((R - 1) z) = 0)
    (hinj : Function.Injective ((ψ₁.prod ψ₂).comp K)) :
    HopfParameterColumnsTransverse R K := by
  apply hopfParameterColumnsTransverse_of_dualPair R K (ψ₁.prod ψ₂) _ hinj
  intro z
  change (ψ₁ ((R - 1) z), ψ₂ ((R - 1) z)) = (0, 0)
  exact Prod.ext (hann₁ z) (hann₂ z)

end

end ProofProject
