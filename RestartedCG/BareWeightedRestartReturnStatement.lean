module

public import RestartedCG.BareCoreInverseChartStatement
public import RestartedCG.BareFullReturnAnalyticAtCoreStatement
public import RestartedCG.WeightedJetsFromActualReturnStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The two-restart expansion of the squared-weight map follows from the affine factor coordinates
and the regular core nodes. -/
def BareWeightedRestartReturn : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (q₀ : ℝ) (z₀ : GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (Craw : GenericWeightedPoint s → ℝ) (Hraw : GenericWeightedPoint s → ℝ[X])
    (bstar : ℝ → Fin s → ℝ) (P Q : ℝ[X]),
    let base : GenericWeightedPoint s := ((q₀,z₀),0)
    let iU : Fin s := ⟨0,by omega⟩
    let q (x : GenericWeightedPoint s) := x.1.1
    let a (x : GenericWeightedPoint s) := x.1.2.1
    let U (x : GenericWeightedPoint s) := x.2*x.1.2.2.1 iU
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    let T (x : GenericWeightedPoint s) := bareCoreFactorProduct s (ξ (q x)) (a x) (U x) (Craw x) (Hraw x)
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) q₀) →
    (∀ h, AnalyticAt ℝ (fun q ↦ η q h) q₀) →
    AnalyticAt ℝ Craw base → SpectralPolynomialCoeffAnalyticAt Hraw base →
    AnalyticAt ℝ bstar q₀ →
    (∀ᶠ x in 𝓝 base, IsMonicOfDegree (Hraw x) (s-2) ∧
      (bareCoreFactorState s (a x) (U x) (Craw x) (Hraw x)).2 = bstar (q x) + x.2 • x.1.2.2.1) →
    IsMonicOfDegree P s → IsMonicOfDegree Q s → IsCoprime P Q →
    T base = P*Q → Function.Injective (ξ q₀) → 0 < Craw base →
    (∀ i, P.eval (ξ q₀ i) ≠ 0) →
    (∀ i, 0 < (ξ q₀ i-z₀.1) / (P.eval (ξ q₀ i) * (Δ q₀).derivative.eval (ξ q₀ i))) →
    (∀ᶠ y in 𝓝 (q₀,z₀), ∀ h, (T (y,0)).eval (η y.1 h) = -Craw (y,0)) →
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
