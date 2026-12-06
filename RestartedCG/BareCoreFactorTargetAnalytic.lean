module

public import RestartedCG.BareCoreFactorTargetAnalyticStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareCoreFactorTargetAnalytic : BareCoreFactorTargetAnalytic := by
  intro E _ _ s ξ a U c H p F hs hξ ha hU hc hH hHDeg
  let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
  let recov (x : E) : ℝ[X] := X - C (a x)
  let dd (x : E) := corePolynomialDividedDifference (Δ x) (a x)
  have hΔ : SpectralPolynomialCoeffAnalyticAt Δ p := by
    intro j
    exact analyticAt_coeff_prod_X_sub_C hξ j
  have hΔMonic (x : E) : IsMonicOfDegree (Δ x) (s+2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hrec : SpectralPolynomialCoeffAnalyticAt recov p := by
    have hX : SpectralPolynomialCoeffAnalyticAt (fun _ : E ↦ X : E → ℝ[X]) p := fun _ ↦ analyticAt_const
    exact hX.sub (spectralPolynomialC_coeffAnalyticAt ha)
  have hrecMonic (x : E) : IsMonicOfDegree (recov x) 1 := isMonicOfDegree_X_sub_one (a x)
  have hDeltaDegree : ∀ᶠ x in 𝓝 p, (Δ x).natDegree < s+3 :=
    Eventually.of_forall fun x ↦ by rw [(hΔMonic x).natDegree_eq]; omega
  have hdd : SpectralPolynomialCoeffAnalyticAt dd p :=
    hΔ.divByMonic hrec hDeltaDegree (Eventually.of_forall hrecMonic)
  refine ⟨((spectralPolynomialC_coeffAnalyticAt hc).add (hΔ.mul hH)).add
    ((spectralPolynomialC_coeffAnalyticAt hU).mul hdd), ?_⟩
  filter_upwards [hHDeg] with x hHx
  have hProd : IsMonicOfDegree (Δ x * H x) (2*s) := by
    have h := (hΔMonic x).mul hHx
    rwa [show s+2+(s-2)=2*s by omega] at h
  have hddDeg : (dd x).natDegree = s+1 := by
    dsimp only [dd, corePolynomialDividedDifference]
    rw [natDegree_divByMonic _ (hrecMonic x).monic, (hΔMonic x).natDegree_eq, (hrecMonic x).natDegree_eq]
    omega
  have hLow : (C (c x) + C (U x) * dd x).natDegree < 2*s := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [natDegree_C]
      omega
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [hddDeg]; omega)
  have hEq : F x = Δ x * H x + (C (c x) + C (U x) * dd x) := by
    dsimp only [F, bareCoreFactorProduct, Δ, dd]
    ring
  rw [hEq]
  exact hProd.add_right hLow

end RestartedCG
