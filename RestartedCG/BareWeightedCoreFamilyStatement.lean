module

public import RestartedCG.BareWeightedAffineCoordinatesStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- A local uniform weighted expansion for the actual two-restart map from the moving spectral
data and one regular coprime phase pair. -/
def BareWeightedCoreFamily : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (q₀ : ℝ) (z₀ : GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (P Q : ℝ[X]),
    let base : GenericWeightedPoint s := ((q₀,z₀),0)
    let iU : Fin s := ⟨0,by omega⟩
    let iC : Fin s := ⟨1,by omega⟩
    let q (x : GenericWeightedPoint s) := x.1.1
    let a (x : GenericWeightedPoint s) := x.1.2.1
    let U (x : GenericWeightedPoint s) := x.2*x.1.2.2.1 iU
    let Craw (x : GenericWeightedPoint s) := c (q x) + x.2*x.1.2.2.1 iC
    let hB (x : GenericWeightedPoint s) (j : Fin (s-2)) := x.1.2.2.1 ⟨j.val+2,by omega⟩
    let Hraw (x : GenericWeightedPoint s) := H (q x) + C x.2*twoRestartLowerVariationPolynomial (hB x)
    let bstar (q : ℝ) := (bareCoreFactorState s 0 0 (c q) (H q)).2
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) q₀) →
    (∀ h, AnalyticAt ℝ (fun q ↦ η q h) q₀) →
    AnalyticAt ℝ c q₀ → SpectralPolynomialCoeffAnalyticAt H q₀ →
    (∀ᶠ q in 𝓝 q₀, IsMonicOfDegree (H q) (s-2)) →
    IsMonicOfDegree P s → IsMonicOfDegree Q s → IsCoprime P Q →
    C (c q₀) + Δ q₀*H q₀ = P*Q → Function.Injective (ξ q₀) → 0 < c q₀ →
    (∀ i, P.eval (ξ q₀ i) ≠ 0) →
    (∀ i, 0 < (ξ q₀ i-z₀.1) / (P.eval (ξ q₀ i) * (Δ q₀).derivative.eval (ξ q₀ i))) →
    (∀ᶠ q in 𝓝 q₀, ∀ h, (C (c q) + Δ q*H q).eval (η q h) = -c q) →
    ∃ w : GenericWeightedPoint s → Fin (s+2) → ℝ,
    ∃ g : ℝ × GenericWeightedState s → GenericWeightedState s,
    ∃ pure : GenericWeightedPoint s → ℝ × (Fin s → ℝ),
      let ext (x : GenericWeightedPoint s × ℝ) (h : Fin 2) := x.2*x.1.1.2.2.2 h
      let G (x : GenericWeightedPoint s × ℝ) :=
        bareFullFactorReturn s (by omega : 2 ≤ s) (ξ (q x.1)) (w x.1) (η (q x.1)) (ext x)
      let F (x : GenericWeightedPoint s × ℝ) : GenericWeightedState s :=
        ((G x).1.1,(G x).1.2-bstar (q x.1),(G x).2)
      let M (x : GenericWeightedPoint s × ℝ) (h : Fin 2) :=
        bareExternalMassMultiplier s (ξ (q x.1)) (w x.1) (η (q x.1)) (ext x) h
      let scale (x : GenericWeightedPoint s) := (x,x.2^2)
      AnalyticAt ℝ w base ∧ AnalyticAt ℝ F (base,0) ∧ AnalyticAt ℝ g (q₀,z₀) ∧
      (∀ᶠ x in 𝓝 base, (∑ i, w x i) = 1 ∧ (∀ i, 0 < w x i) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ (q x)) (w x) =
          bareCoreFactorState s (a x) (U x) (Craw x) (Hraw x)) ∧
      AnalyticAt ℝ pure base ∧
      (∀ᶠ x in 𝓝 base, (F (x,0)).1 = a x + x.2*(pure x).1 ∧
        (F (x,0)).2.1 = x.2 • x.1.2.2.1+x.2^2 • (pure x).2) ∧
      (∀ᶠ y in 𝓝 (q₀,z₀), (g y).1 = (2*(Δ y.1).eval y.2.1 / Craw (y,0))*y.2.2.1 iU ∧
        (∀ j, HasDerivAt (fun r ↦ (F ((y,0),r)).2.1 j) ((g y).2.1 j-(pure (y,0)).2 j) 0) ∧
        (∀ h, ∃ md : ℝ, HasDerivAt (fun t ↦ M (scale (y,t)) h) md 0 ∧
          (g y).2.2 h = y.2.2.2 h*md)) ∧
      ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
        ∀ n ≥ N, ∀ y ∈ Metric.closedBall (q₀,z₀) ρ,
          AnalyticAt ℝ (genericWeightedDefect s (F ∘ scale) g n) y ∧
          ‖genericWeightedDefect s (F ∘ scale) g n y‖ ≤ C / (n : ℝ)^2 ∧
          ‖fderiv ℝ (genericWeightedDefect s (F ∘ scale) g n) y‖ ≤ C / (n : ℝ)^2

end RestartedCG
