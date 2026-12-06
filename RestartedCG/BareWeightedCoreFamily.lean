module

public import RestartedCG.BareWeightedCoreFamilyStatement
public import RestartedCG.BareWeightedAffineCoordinates
public import RestartedCG.BareWeightedRestartReturn

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareWeightedCoreFamily : BareWeightedCoreFamily := by
  intro s hs q₀ z₀ ξ η c H P Q base iU iC q a U Craw hB Hraw bstar Δ
    hξ hη hc hH hDeg hP hQ hPQ hT hInjective hcPos hPeval hW hNeutral
  obtain ⟨hCraw,hHraw,hBstar,hCoords⟩ := bareWeightedAffineCoordinates s hs q₀ z₀ c H hc hH hDeg
  have hC₀ (y : ℝ × GenericWeightedState s) : Craw (y,0) = c y.1 := by simp [Craw,q]
  have hH₀ (y : ℝ × GenericWeightedState s) : Hraw (y,0) = H y.1 := by simp [Hraw,q]
  have hU₀ (y : ℝ × GenericWeightedState s) : U (y,0) = 0 := zero_mul _
  have hTbase : bareCoreFactorProduct s (ξ (q base)) (a base) (U base) (Craw base) (Hraw base) = P*Q := by
    rw [hC₀ (q₀,z₀),hH₀ (q₀,z₀),hU₀ (q₀,z₀)]
    simpa [bareCoreFactorProduct,Δ,base,q] using hT
  have hNeutral' : ∀ᶠ y : ℝ × GenericWeightedState s in 𝓝 (q₀,z₀), ∀ h,
      (bareCoreFactorProduct s (ξ y.1) y.2.1 (U (y,0)) (Craw (y,0)) (Hraw (y,0))).eval (η y.1 h) =
        -Craw (y,0) := by
    filter_upwards [continuousAt_fst.eventually hNeutral] with y hy h
    rw [hC₀,hH₀,hU₀]
    simpa [bareCoreFactorProduct,Δ] using hy h
  exact bareWeightedRestartReturn s hs q₀ z₀ ξ η Craw Hraw bstar P Q hξ hη hCraw hHraw hBstar hCoords
    hP hQ hPQ hTbase hInjective ((hC₀ (q₀,z₀)).symm ▸ hcPos) hPeval hW hNeutral'

end RestartedCG
