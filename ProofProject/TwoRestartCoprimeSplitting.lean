module

public import ProofProject.SpectralPhaseSplitting

@[expose] public section


/-!
# Linear-equivalence packaging of the degree-uniform split

`SpectralPhaseSplitting` already proves the arbitrary-degree
Sylvester map injective and surjective. This module gives that existing
map as the linear equivalence needed by the nonlinear inverse-function
argument; it intentionally does not duplicate the polynomial algebra.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Domain and codomain of the existing Sylvester map have equal finite
dimension. -/
theorem twoRestartCoprimeSplitting_finrank_eq (r : ℕ) :
    Module.finrank ℝ (degreeLT ℝ r × degreeLT ℝ r) =
      Module.finrank ℝ (degreeLT ℝ (2 * r)) := by
  rw [Module.finrank_prod]
  have hfr := LinearEquiv.finrank_eq (degreeLTEquiv ℝ r)
  have htwo := LinearEquiv.finrank_eq (degreeLTEquiv ℝ (2 * r))
  rw [hfr, htwo, Module.finrank_fin_fun, Module.finrank_fin_fun]
  omega

/-- Coprime splitting as a linear equivalence, built from the generic
phase-splitting map. -/
def twoRestartCoprimeSplittingLinearEquiv
    {r : ℕ} {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r)
    (hQ : IsMonicOfDegree Q r)
    (hcoprime : IsCoprime P Q) :
    (degreeLT ℝ r × degreeLT ℝ r) ≃ₗ[ℝ] degreeLT ℝ (2 * r) :=
  LinearEquiv.ofBijective
    (scalarPhaseSplittingLinearMap P Q hP hQ)
    ⟨scalarPhaseSplittingLinearMap_injective hP hQ hcoprime,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (twoRestartCoprimeSplitting_finrank_eq r)).mp
        (scalarPhaseSplittingLinearMap_injective hP hQ hcoprime)⟩

/-- Compatibility alias for the exact unique split used by modules. -/
theorem twoRestart_existsUnique_coprimeSplitting
    {r : ℕ} {P Q R : ℝ[X]}
    (hP : IsMonicOfDegree P r)
    (hQ : IsMonicOfDegree Q r)
    (hcoprime : IsCoprime P Q)
    (hR : R.degree < 2 * r) :
    ∃! pq : degreeLT ℝ r × degreeLT ℝ r,
      Q * pq.1.1 + P * pq.2.1 = R :=
  existsUnique_scalarPhaseSplitting hP hQ hcoprime hR

end

end ProofProject
