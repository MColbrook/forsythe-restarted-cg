module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

/-- Regularity of the moment equations and the two equivalent weight
updates at a single restart phase. -/
structure SupportedWeightPhaseRegularity {ι : Type*} [Fintype ι]
    (s : ℕ) (lam w : ι → ℝ) : Prop where
  gram_posDef : (finiteMomentGram s lam w).PosDef
  det_pos : 0 < (finiteMomentGram s lam w).det
  polynomial_monic : (canonicalMonicPolynomial s lam w).Monic
  polynomial_degree : (canonicalMonicPolynomial s lam w).natDegree = s
  polynomial_zero_sign : 0 < (-1 : ℝ) ^ s * (canonicalMonicPolynomial s lam w).eval 0
  monic_energy_pos : 0 < canonicalMonicEnergy s lam w
  residual_energy_pos : 0 < canonicalResidualEnergy s lam w
  map_eq_monic : generalSquaredWeightMap s lam w = generalMonicSquaredWeightMap s lam w
  monic_energy_analytic : AnalyticAt ℝ (canonicalMonicEnergy s lam) w
  map_analytic : AnalyticAt ℝ (generalSquaredWeightMap s lam) w

/-- The two phases of the squared-weight return have nonsingular Gram
systems and positive energies when each phase contains at least s+1
positive masses. The return is smooth in an ambient neighbourhood. -/
def SupportedWeightReturnRegularity.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam w : ι → ℝ),
    0 < s → Function.Injective lam → (∀ i, 0 < lam i) →
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < w (e j)) →
    let T := generalSquaredWeightMap s lam
    (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < T w (e j)) →
    SupportedWeightPhaseRegularity s lam w ∧ SupportedWeightPhaseRegularity s lam (T w) ∧
    (∀ i, 0 ≤ T w i) ∧ (∑ i, T w i) = 1 ∧
    (∀ i, 0 ≤ T (T w) i) ∧ (∑ i, T (T w) i) = 1 ∧
    AnalyticAt ℝ (T ∘ T) w ∧ ContDiffAt ℝ ⊤ (T ∘ T) w ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ v in 𝓝 w,
      ε ≤ canonicalMonicEnergy s lam v ∧ ε ≤ canonicalMonicEnergy s lam (T v))

end RestartedCG
