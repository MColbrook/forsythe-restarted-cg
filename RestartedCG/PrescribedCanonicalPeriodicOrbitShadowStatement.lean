module

public import RestartedCG.PrescribedCanonicalFloquetForRealOrbitStatement
public import RestartedCG.PrescribedSampledFloquetOrbitStatement

@[expose] public section


open Filter NormedSpace
open scoped Topology

namespace ForsytheCG

/-- The actual periodic variational equation supplies the Floquet
coefficients in the unique sampled rescaled orbit. -/
def PrescribedCanonicalPeriodicOrbitShadow : Prop :=
  let E := Fin 7 → ℝ
  let R := E →L[ℝ] E
  let Z := Fin 7 → ℂ
  let C := Z →L[ℂ] Z
  ∀ (I : Type) (F R₀ : ℝ → E → E) (G : E → E) (G' : E → R) (G'' : E → E →L[ℝ] R)
    (γ : ℝ → E) (J : R) (Q : Fin 7 → C) (T ω : ℝ) (weight : ℝ → E → I → ℝ),
    let K := supplementDyadic 80000000
    let D := supplementDyadic 3000000
    let δ := supplementDyadic (-81000000)
    let τ := prescribedHarmonicTime
    let t := fun k ↦ ((prescribedStart+k : ℕ) : ℝ)⁻¹
    let w := fun k ↦ Real.sqrt ((prescribedStart+k : ℕ) : ℝ)
    let Jc := complexifyMaxMatrix 7 J
    let A := fun u ↦ G' (γ u)
    3/2 < T → T < 2 → |T*ω-2*Real.pi| ≤ 1/2048 →
    (∑ j, Q j) = 1 →
    (∀ j, Jc*Q j = fourierSpectrumValue ω j • Q j ∧
      Q j*Jc = fourierSpectrumValue ω j • Q j) →
    (∀ i j, Q i*Q j = if i = j then Q i else 0) →
    (∀ j, Module.finrank ℂ (Q j).toLinearMap.range = 1) →
    (∀ j, ‖Q j‖ ≤ supplementDyadic 18100000) →
    Function.Periodic γ T → (∀ u, HasDerivAt γ (G (γ u)) u) →
    (∀ u, HasFDerivAt G (G' (γ u)) (γ u) ∧ HasFDerivAt G' (G'' (γ u)) (γ u)) →
    (∀ u, ‖G (γ u)‖ ≤ D ∧ ‖G' (γ u)‖ ≤ D ∧ ‖G'' (γ u)‖ ≤ D) →
    (∀ u, ‖A u - J‖ ≤ supplementDyadic (-300000000)) →
    (∀ k v, ‖v‖ ≤ K*δ →
      HasFDerivAt G (G' (γ (τ k)+v)) (γ (τ k)+v) ∧ ‖G' (γ (τ k)+v)-A (τ k)‖ ≤ D*‖v‖) →
    (∀ k v, ‖v‖ ≤ K*δ →
      F (t k) (γ (τ k)+v) = γ (τ k)+v+(t k) • G (γ (τ k)+v)+(t k)^2 • R₀ (t k) (γ (τ k)+v) ∧
      ‖R₀ (t k) (γ (τ k)+v)‖ ≤ D) →
    (∀ k v u, ‖v‖ ≤ K*δ → ‖u‖ ≤ K*δ →
      ‖R₀ (t k) (γ (τ k)+v)-R₀ (t k) (γ (τ k)+u)‖ ≤ D*‖v-u‖) →
    (∀ k z, ‖z-γ (τ k)‖ ≤ K*(w k)⁻¹ → ∀ i, 0 < weight (t k) z i) →
    ∃ (X Y : ℝ → R) (B S : R),
      X 0 = 1 ∧ (∀ u, HasDerivAt X (A u*X u) u) ∧
      (∀ u, HasDerivAt Y (-(Y u*A u)) u ∧ X u*Y u = 1 ∧ Y u*X u = 1) ∧
      exp (T • B) = X T ∧ S*S = S ∧ Commute B S ∧
      PrescribedCanonicalRealFloquetWitness E Z (finiteRealInclusion 7) (finiteRealPart 7)
        (complexifyMaxMatrix 7 (X T)) T B S ∧
      (let Q₀ := fun u : ℝ ↦ exp (u • B)*Y u
       let error := fun k z ↦ Q₀ (τ k) (z-γ (τ k))
       let admissible := fun z : ℕ → E ↦
        (∀ k, ‖error k (z k)‖ ≤ (w k)⁻¹) ∧ S (error 0 (z 0)) = 0 ∧
        ∀ k, z (k+1) = F (t k) (z k)
       (∃! z : ℕ → E, admissible z) ∧
       (∀ z, admissible z → (∀ k, ‖z k-γ (τ k)‖ ≤ K*(w k)⁻¹) ∧
         Tendsto (fun k ↦ z k-γ (τ k)) atTop (𝓝 0) ∧
         ∀ k i, 0 < weight (t k) (z k) i))

end ForsytheCG
