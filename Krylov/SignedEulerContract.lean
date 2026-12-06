module
public import RestartedCG.BareRawChartFromFamilyStatement
public import RestartedCG.GenericCoreAnalyticRecoveryStatement
public import Krylov.MixedMeasures

/-! Statement of the parametric signed two-restart expansion in physical
weight coordinates. The core normalization, both Gram matrices and the
canonical factors occur in the conclusion. -/
@[expose] public section
open Filter Polynomial RestartedCG ProofProject
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEulerContract

def ParametricExpansion : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (y₀ : ℝ × GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (P₀ Q₀ : ℝ[X]),
    let q₀ := y₀.1
    let a₀ := y₀.2.1
    let p₀ : RawCoreChart s := ((q₀,a₀),0)
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    (∀ᶠ q in 𝓝 q₀, (∀ i, AnalyticAt ℝ (fun r ↦ ξ r i) q) ∧
      (∀ h, AnalyticAt ℝ (fun r ↦ η r h) q) ∧ AnalyticAt ℝ c q ∧
      SpectralPolynomialCoeffAnalyticAt H q ∧ IsMonicOfDegree (H q) (s-2) ∧
      ∀ h, (C (c q)+Δ q*H q).eval (η q h) = -c q) →
    IsMonicOfDegree P₀ s → IsMonicOfDegree Q₀ s → IsCoprime P₀ Q₀ →
    C (c q₀)+Δ q₀*H q₀ = P₀*Q₀ → Function.Injective (ξ q₀) → 0 < c q₀ →
    (∀ i, P₀.eval (ξ q₀ i) ≠ 0) →
    (∀ i, ξ q₀ i ≠ 0) →
    0 < ∑ i,genericCoreRawWeight s (ξ q₀) P₀ a₀ i →
    KrylovAnalysis.Signed.SameSign (ξ q₀) (bareCoreReconstructedWeights s (ξ q₀) a₀ P₀) →
    (∀ i, ξ q₀ i ≠ a₀) → (∀ i h, ξ q₀ i ≠ η q₀ h) → (∀ h, η q₀ h ≠ a₀) →
    P₀.eval a₀ ≠ 0 → Q₀.eval a₀ ≠ 0 →
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ,
      let P (qa : ℝ × ℝ) := canonicalMonicPolynomial s (ξ qa.1) (w (qa,0))
      let Q (qa : ℝ × ℝ) := canonicalMonicPolynomial s (ξ qa.1)
        (generalMonicSquaredWeightMap s (ξ qa.1) (w (qa,0)))
      let F := bareRawRestart s hs ξ η c H w
      let g := sourceWeightedRestartField s hs Δ η c P Q F
      let raw := F ∘ rawWeightedInput s
      P (q₀,a₀) = P₀ ∧ Q (q₀,a₀) = Q₀ ∧ AnalyticAt ℝ w p₀ ∧
      (∀ᶠ x in 𝓝 p₀,
        let D := canonicalMonicPolynomial s (ξ x.1.1) (w x)
        let u := generalMonicSquaredWeightMap s (ξ x.1.1) (w x)
        let Dplus := canonicalMonicPolynomial s (ξ x.1.1) u
        let cX := bareRawFactorC s hs c x
        let HX := bareRawFactorH s hs H x
        (∑ i,w x i)=1 ∧ KrylovAnalysis.Signed.SameSign (ξ x.1.1) (w x) ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det≠0 ∧ (finiteMomentGram s (ξ x.1.1) u).det≠0 ∧
        D*Dplus=bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 ⟨0,by omega⟩) cX HX ∧
        bareCoreFactorCoordinates s (by omega) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 ⟨0,by omega⟩) cX HX) ∧
      ∃ r > 0,
      (∀ y : ℝ × GenericWeightedState s, (y.1,y.2.1) ∈ Metric.ball (q₀,a₀) r →
        AnalyticAt ℝ g y ∧ AnalyticAt ℝ F ((((y.1,y.2.1),0)),0)) ∧
      ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K →
        (∀ y ∈ K, (y.1,y.2.1) ∈ Metric.ball (q₀,a₀) r) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
        ∀ n ≥ N, ∀ y ∈ K,
          AnalyticAt ℝ (genericWeightedDefect s raw g n) y ∧
          ‖genericWeightedDefect s raw g n y‖ ≤ C/(n : ℝ)^2 ∧
          ‖fderiv ℝ (genericWeightedDefect s raw g n) y‖ ≤ C/(n : ℝ)^2

end ForsytheKrylov.SignedEulerContract
