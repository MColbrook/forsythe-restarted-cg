module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Both directional differentials of the ray integrand. The profile is affine in its functional
argument. -/
def HopfRayDifferentials : Prop :=
  ∀ (X E Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (φ : X → E) (φ₁ : X → X →L[ℝ] E) (φ₂ : X → X →L[ℝ] E)
      (J : E → Z →L[ℝ] Z) (J₁ : E → E →L[ℝ] Z →L[ℝ] Z)
      (J₂ : E →L[ℝ] E →L[ℝ] Z →L[ℝ] Z)
      (w₀ : Z) (W₁ : X →L[ℝ] Z) (x : X),
      let W := fun y ↦ w₀+W₁ y
      HasFDerivAt φ (φ₁ x) x →
      (∀ u, HasFDerivAt (fun y ↦ φ₁ y u) (φ₂ u) x) →
      HasFDerivAt J (J₁ (φ x)) (φ x) →
      HasFDerivAt J₁ J₂ (φ x) →
      (∃ L : X →L[ℝ] Z,
        HasFDerivAt (fun y ↦ J (φ y) (W y)) L x ∧
        ∀ v, L v = J₁ (φ x) (φ₁ x v) (W x)+J (φ x) (W₁ v)) ∧
      (∀ u : X, ∃ K : X →L[ℝ] Z,
        HasFDerivAt (fun y ↦ J₁ (φ y) (φ₁ y u) (W y)+J (φ y) (W₁ u)) K x ∧
        ∀ v, K v = J₂ (φ₁ x v) (φ₁ x u) (W x)+J₁ (φ x) (φ₂ u v) (W x)+
          J₁ (φ x) (φ₁ x u) (W₁ v)+J₁ (φ x) (φ₁ x v) (W₁ u))

end ForsytheCG
