module

public import RestartedCG.HopfRayArgumentStatement
public import RestartedCG.HopfRayDifferentialsStatement
public import RestartedCG.UniformIntervalJetStatement

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

/-- The actual differential of the integrand before integration. -/
noncomputable def hopfRayIntegrandDifferential {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p e : X →L[ℝ] ℝ) (W₁ : X →L[ℝ] Z) (W₀ : Z) (z z₁ : ℝ → Z) (q₀ s : ℝ)
    (J : (ℝ × Z) → Z →L[ℝ] Z) (J₁ : (ℝ × Z) → (ℝ × Z) →L[ℝ] Z →L[ℝ] Z)
    (x : X) : X →L[ℝ] Z :=
  let φ := hopfRayArgument p e W₁ W₀ z q₀ s x
  let φ₁ := hopfRayArgumentFirst p e W₁ W₀ z₁ q₀ s x
  (J φ).comp W₁ + ((J₁ φ).comp φ₁).flip (W₀+W₁ x)

/-- The exact ray integral in the Hopf operator has the first-derivative
and quadratic remainder bounds uniformly at each circle point. -/
def PrescribedHopfRayJet : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (S : Set X) (p e : X →L[ℝ] ℝ) (W₁ : X →L[ℝ] Z) (W₀ : Z) (z z₁ z₂ : ℝ → Z) (q₀ : ℝ)
    (J : (ℝ × Z) → Z →L[ℝ] Z) (J₁ : (ℝ × Z) → (ℝ × Z) →L[ℝ] Z →L[ℝ] Z)
    (J₂ : (ℝ × Z) → (ℝ × Z) →L[ℝ] (ℝ × Z) →L[ℝ] Z →L[ℝ] Z),
    let W := fun x ↦ W₀+W₁ x
    let q := fun x ↦ q₀+p x
    let φ := fun s ↦ hopfRayArgument p e W₁ W₀ z q₀ s
    let g := fun s x ↦ J (φ s x) (W x)
    let L := fun s ↦ hopfRayIntegrandDifferential p e W₁ W₀ z z₁ q₀ s J J₁
    let D := supplementDyadic 3000010
    let w := supplementDyadic 30002
    let pmax := supplementDyadic 21200002
    let qmax := supplementDyadic 64000001
    let C := D*(pmax^2+qmax)*w+2*D*pmax
    let ray := fun x ↦ ∫ s in (0 : ℝ)..1, g s x
    let rayD := fun x ↦ ∫ s in (0 : ℝ)..1, L s x
    Convex ℝ S → ‖p‖ ≤ 1 → ‖e‖ ≤ 1 → ‖W₁‖ ≤ 1 →
    (∀ x ∈ S, ‖W x‖ ≤ w ∧ |e x| ≤ supplementDyadic (-350000000) ∧
      HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
      HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S,
      HasFDerivAt J (J₁ (φ s x)) (φ s x) ∧ HasFDerivAt J₁ (J₂ (φ s x)) (φ s x) ∧
      ‖J₁ (φ s x)‖ ≤ D ∧ (∀ a, ‖J₂ (φ s x) a‖ ≤ D*‖a‖)) →
    (∀ x ∈ S, IntervalIntegrable (fun s ↦ g s x) volume 0 1 ∧
      IntervalIntegrable (fun s ↦ L s x) volume 0 1) →
    (∀ x ∈ S, ∀ y ∈ S, ‖rayD y-rayD x‖ ≤ C*‖y-x‖) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖ray y-ray x-rayD x (y-x)‖ ≤ C*‖y-x‖^2)

end ForsytheCG
