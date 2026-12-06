module

public import ProofProject.FiniteGeometric

@[expose] public section


/-!
# One geometric envelope for all external restart-two modes
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralWeightOutsideMass (S : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ S), spectralWeight y i

theorem twoStepOrbit_external_even_mass_geometric
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (nhds (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
    (haE : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds aE))
    (hbE : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n))))
      atTop (nhds bE))
    (haO : Tendsto
      (fun n ↦ twoMonicLinearCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds aO))
    (hbO : Tendsto
      (fun n ↦ twoMonicConstantCoeff lam (spectralWeight (y (2 * n + 1))))
      atTop (nhds bO))
    (hh : 0 < h)
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (nhds h))
    (hprod : ∀ j ∈ S,
      twoStepLimitEval aE bE (lam j) * twoStepLimitEval aO bO (lam j) = h)
    (hcomplete : ∀ i,
      twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) = h →
        i ∈ S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ι → ℝ}
    (hu : Tendsto (fun n ↦ y (2 * φ n)) atTop (nhds u))
    (huSupport : activeIndices u = S) :
    ∃ (theta C : ℝ) (N : ℕ),
      0 < theta ∧ theta < 1 ∧ 0 ≤ C ∧
        ∀ j : ℕ,
          spectralWeightOutsideMass S (y (2 * (N + j))) ≤ C * theta ^ j := by
  let T := Finset.univ.filter (fun i ↦ i ∉ S)
  obtain ⟨theta, C, N, htheta0, htheta1, hC, hbound⟩ :=
    finite_sum_geometric_bound
      (w := fun i n ↦ spectralWeight (y (2 * n)) i) (T := T)
      (fun _ _ ↦ sq_nonneg _)
      (by
        intro i hi
        have hiS : i ∉ S := (Finset.mem_filter.mp hi).2
        exact twoStepOrbit_external_weight_geometric
          hlam hS hblock hq haE hbE haO hbO hh hH hprod hcomplete
          hφ hu huSupport i hiS)
  exact ⟨theta, C, N, htheta0, htheta1, hC, by
    intro j
    simpa [spectralWeightOutsideMass, T] using hbound j⟩

end

end ProofProject
