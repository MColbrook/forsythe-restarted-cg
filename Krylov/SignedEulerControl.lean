module
public import Krylov.SignedEulerOrbit
public import Krylov.SignedRecoveryTube

/-! Local data for a moving signed polynomial family. All sections refer
to the same core inverse and rescaled two-restart map. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial ProofProject RestartedCG KrylovAnalysis
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

abbrev nodal {s : ℕ} (ξ : ℝ → Fin (s+2) → ℝ) (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
abbrev phaseP {s : ℕ} (ξ : ℝ → Fin (s+2) → ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ) (v : ℝ × ℝ) :=
  canonicalMonicPolynomial s (ξ v.1) (w (v,0))
abbrev phaseQ {s : ℕ} (ξ : ℝ → Fin (s+2) → ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ) (v : ℝ × ℝ) :=
  canonicalMonicPolynomial s (ξ v.1) (generalMonicSquaredWeightMap s (ξ v.1) (w (v,0)))
abbrev rawField {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ) :=
  sourceWeightedRestartField s hs (nodal ξ) η c (phaseP ξ w) (phaseQ ξ w) (bareRawRestart s hs ξ η c H w)

/-- Algebraic, sign and regularity hypotheses on the moving core and its
two negative-neutral nodes. -/
structure PolynomialFamily {s : ℕ} (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (P Q H : ℝ → ℝ[X]) (q₀ a₀ : ℝ) (e₀ : Fin 2 → ℝ) : Prop where
  regular : ∀ᶠ q in 𝓝 q₀, (∀ i,AnalyticAt ℝ (fun v => ξ v i) q) ∧
    (∀ i,AnalyticAt ℝ (fun v => η v i) q) ∧ AnalyticAt ℝ c q ∧
    SpectralPolynomialCoeffAnalyticAt H q ∧ IsMonicOfDegree (H q) (s-2) ∧
    IsMonicOfDegree (P q) s ∧ IsMonicOfDegree (Q q) s ∧
    P q*Q q=C (c q)+nodal ξ q*H q ∧ (∀ h,(P q).eval (η q h)*(Q q).eval (η q h) = -c q)
  analyticP : SpectralPolynomialCoeffAnalyticAt P q₀
  analyticQ : SpectralPolynomialCoeffAnalyticAt Q q₀
  coprime : IsCoprime (P q₀) (Q q₀)
  positive : 0 < c q₀
  distinct : Function.Injective (Sum.elim (ξ q₀) (η q₀))
  nonzero : ∀ i,Sum.elim (ξ q₀) (η q₀) i≠0
  away : ∀ i,Sum.elim (ξ q₀) (η q₀) i≠a₀
  strictP : (P q₀).eval a₀≠0
  strictQ : (Q q₀).eval a₀≠0
  sign : Signed.SameSign (Sum.elim (ξ q₀) (η q₀)) (Sum.elim (Signed.phaseMass (ξ q₀) a₀ (Q q₀)) e₀)

/-- Pointwise inputs to sourceOrbit. They hold on a common neighborhood
of the critical parameter and root. -/
def Point {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (P Q H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ) (v : ℝ × ℝ) : Prop :=
    let q := v.1
    let A := v.2
    let mass := w ((q,A),0)
    let next := generalMonicSquaredWeightMap s (ξ q) mass
    (∀ B e, AnalyticAt ℝ (rawField hs ξ η c H w) (q,A,B,e)) ∧
    (∀ i, ξ q i≠A) ∧ (∀ h, η q h≠A) ∧ (P q).eval A≠0 ∧ (Q q).eval A≠0 ∧
    phaseP ξ w (q,A)=P q ∧ phaseQ ξ w (q,A)=Q q ∧ (∑ i,mass i)=1 ∧
    (finiteMomentGram s (ξ q) mass).det≠0 ∧ (finiteMomentGram s (ξ q) next).det≠0 ∧
    bareCoreFactorCoordinates s (by omega) (ξ q) mass=bareCoreFactorState s A 0 (c q) (H q)

structure FamilyControl {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (P Q H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (q₀ a₀ : ℝ) (e₀ : Fin 2 → ℝ) where
  D : Set (ℝ × ℝ)
  openD : IsOpen D
  base : (q₀,a₀)∈D
  point : ∀ v ∈ D,Point hs ξ η c P Q H w v
  sheets : ∀ᶠ v : ℝ × ℝ × (Fin 2 → ℝ) in 𝓝 (q₀,a₀,e₀), ∀ B : Fin s → ℝ,
    SignedRecovery.Sheet hs ξ η c H w v.1 (v.2.1,B,v.2.2)
  expansion : ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K →
    (∀ y ∈ K,(y.1,y.2.1)∈D) → ∃ C N, 0 ≤ C ∧ 1 ≤ N ∧ ∀ n ≥ N,∀ y∈K,
      let raw := bareRawRestart s hs ξ η c H w ∘ rawWeightedInput s
      let e := genericWeightedDefect s raw (rawField hs ξ η c H w) n
      AnalyticAt ℝ e y ∧ ‖e y‖≤C/(n : ℝ)^2 ∧ ‖fderiv ℝ e y‖≤C/(n : ℝ)^2

end ForsytheKrylov.SignedEuler