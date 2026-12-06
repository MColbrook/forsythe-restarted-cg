module

public import RestartedCG.PrescribedHopfRayBoundsStatement

@[expose] public section


namespace ForsytheCG

/-- The actual argument of the field derivative in (S.6.3). -/
noncomputable def hopfRayArgument {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p e : X →L[ℝ] ℝ) (W₁ : X →L[ℝ] Z) (W₀ : Z) (z : ℝ → Z)
    (q₀ s : ℝ) (x : X) : ℝ × Z :=
  (q₀+p x, z (q₀+p x) + (s*e x) • (W₀+W₁ x))

noncomputable def hopfRayArgumentFirst {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p e : X →L[ℝ] ℝ) (W₁ : X →L[ℝ] Z) (W₀ : Z) (z₁ : ℝ → Z)
    (q₀ s : ℝ) (x : X) : X →L[ℝ] (ℝ × Z) :=
  p.prod (p.smulRight (z₁ (q₀+p x)) + s • (e.smulRight (W₀+W₁ x) + (e x) • W₁))

noncomputable def hopfRayArgumentSecond {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p e : X →L[ℝ] ℝ) (W₁ : X →L[ℝ] Z) (z₂ : ℝ → Z)
    (q₀ s : ℝ) (x u : X) : X →L[ℝ] (ℝ × Z) :=
  (0 : X →L[ℝ] ℝ).prod (p.smulRight ((p u) • z₂ (q₀+p x)) +
    s • ((e u) • W₁ + e.smulRight (W₁ u)))

/-- Differentiating the actual argument gives the exact two numerical
bounds from the equilibrium and profile bounds in (S.6.10). -/
def PrescribedHopfRayArgument : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (p e : X →L[ℝ] ℝ) (W₁ : X →L[ℝ] Z) (W₀ : Z)
    (z z₁ z₂ : ℝ → Z) (q₀ s : ℝ) (x : X),
    let q := q₀+p x
    let φ := hopfRayArgument p e W₁ W₀ z q₀ s
    let φ₁ := hopfRayArgumentFirst p e W₁ W₀ z₁ q₀ s
    let φ₂ := hopfRayArgumentSecond p e W₁ z₂ q₀ s
    s ∈ Set.Icc (0 : ℝ) 1 → ‖p‖ ≤ 1 → ‖e‖ ≤ 1 → ‖W₁‖ ≤ 1 →
    ‖W₀+W₁ x‖ ≤ supplementDyadic 30002 →
    |e x| ≤ supplementDyadic (-350000000) →
    HasDerivAt z (z₁ q) q → ‖z₁ q‖ ≤ supplementDyadic 21200000 →
    HasDerivAt z₁ (z₂ q) q → ‖z₂ q‖ ≤ supplementDyadic 64000000 →
    HasFDerivAt φ (φ₁ x) x ∧ ‖φ₁ x‖ < supplementDyadic 21200002 ∧
    (∀ u, HasFDerivAt (fun y ↦ φ₁ y u) (φ₂ x u) x) ∧
    (∀ u, ‖u‖ ≤ 1 → ‖φ₂ x u‖ < supplementDyadic 64000001)

end ForsytheCG
