module

public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

/-- The dyadic bounds for the argument of the ray integral and the two
Newton estimates, retaining the unnormalized (L^2) factor. -/
def PrescribedHopfRayBounds : Prop :=
  let D := supplementDyadic 3000010
  let W := supplementDyadic 30002
  let p := supplementDyadic 21200002
  let q := supplementDyadic 64000001
  1 + supplementDyadic 21200000 + W + supplementDyadic (-350000000) < p ∧
  supplementDyadic 64000000 + 2 < q ∧
  Real.sqrt (2*Real.pi) * (D*(p^2+q)*W + 2*D*p) + 2 < supplementDyadic 70000000 ∧
  Real.sqrt (2*Real.pi) * (D*W^2) < supplementDyadic 30000000

/-- The four pointwise terms of the second differential of the ray
integrand have the joint norm bound used in (S.6.5). -/
def PrescribedHopfIntegrandSecondBound : Prop :=
  ∀ (X E Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (φ₁ : X →L[ℝ] E) (φ₂ : X → X →L[ℝ] E) (W₁ : X →L[ℝ] Z)
      (J₁ : E →L[ℝ] Z →L[ℝ] Z) (J₂ : E →L[ℝ] E →L[ℝ] Z →L[ℝ] Z) (W : Z),
      let D := supplementDyadic 3000010
      let w := supplementDyadic 30002
      let p := supplementDyadic 21200002
      let q := supplementDyadic 64000001
      ‖φ₁‖ ≤ p → (∀ u, ‖u‖ ≤ 1 → ‖φ₂ u‖ ≤ q) → ‖W₁‖ ≤ 1 → ‖W‖ ≤ w → ‖J₁‖ ≤ D →
      (∀ a, ‖J₂ a‖ ≤ D*‖a‖) →
      ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ‖J₂ (φ₁ v) (φ₁ u) W + J₁ (φ₂ u v) W +
          J₁ (φ₁ u) (W₁ v) + J₁ (φ₁ v) (W₁ u)‖ ≤ D*(p^2+q)*w + 2*D*p

end ForsytheCG
