module

public import RestartedCG.PrescribedScaledOrbitDomainStatement
public import RestartedCG.QuarticExamplePositivity
public import RestartedCG.QuarticExampleContractions

@[expose] public section


open ProofProject Set

namespace ForsytheCG

private theorem dyadicPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _
private theorem dyadicLe {i j : ℤ} (h : i ≤ j) : supplementDyadic i ≤ supplementDyadic j :=
  zpow_le_zpow_right₀ (by norm_num) h

set_option maxHeartbeats 850000 in
theorem prescribedScaledOrbitDomain : PrescribedScaledOrbitDomain := by
  intro E _ _ d hd q hq v₀ a V W center γ K δ τ weight ha hV hW ha₀ hV₀ hW₀ hv₀ hw₀ hγ
  have hNreal : (prescribedStart : ℝ) = supplementDyadic 1200000000 := prescribedCGScales.2.2.2.2.2
  have hN : 0 < (prescribedStart : ℝ) := hNreal.symm ▸ dyadicPos _
  have hTime (k : ℕ) : 0 < τ k ∧ τ k ≤ supplementDyadic (-2000000) := by
    have hx : (prescribedStart : ℝ) ≤ ((prescribedStart+k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right prescribedStart k
    have hx₀ := hN.trans_le hx
    refine ⟨inv_pos.mpr hx₀,?_⟩
    change (((prescribedStart+k : ℕ) : ℝ)⁻¹) ≤ _
    calc
      _ ≤ (prescribedStart : ℝ)⁻¹ := (inv_le_inv₀ hx₀ hN).2 hx
      _ = supplementDyadic (-1200000000) := by
        rw [hNreal, supplementDyadic, supplementDyadic,zpow_neg]
      _ ≤ _ := dyadicLe (by norm_num)
  refine ⟨hTime,?_⟩
  intro k z hz
  have hSmall : ‖z-center‖ ≤ supplementDyadic (-99) := by
    have hD : K*δ = supplementDyadic (-1000000) := by
      change supplementDyadic 80000000 * supplementDyadic (-81000000) = _
      rw [show supplementDyadic 80000000 * supplementDyadic (-81000000) =
        supplementDyadic (80000000 + -81000000) from
        (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm]
      congr 1 <;> norm_num
    rw [hD] at hz
    calc
      _ ≤ ‖z-γ k‖+‖γ k-center‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ supplementDyadic (-1000000)+supplementDyadic (-100) := add_le_add hz (hγ k)
      _ ≤ supplementDyadic (-100)+supplementDyadic (-100) := add_le_add (dyadicLe (by norm_num)) le_rfl
      _ = _ := by
        rw [← two_mul,show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm]
        exact (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) 1 (-100)).symm
  have hOp {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : E →L[ℝ] B) (hL : ‖L‖ ≤ 1) :
      ‖L z-L center‖ ≤ supplementDyadic (-99) := by
    rw [← map_sub]
    exact (L.le_opNorm _).trans (by simpa only [one_mul] using
      (mul_le_mul hL hSmall (norm_nonneg _) zero_le_one))
  have haz : |a z-d.alpha q| ≤ supplementDyadic (-24) := by
    rw [← ha₀,← Real.norm_eq_abs]
    exact (hOp a ha).trans (dyadicLe (by norm_num))
  have hVz (i : Fin 4) : |V z i-v₀ i| ≤ 1 := by
    rw [← hV₀,← Real.norm_eq_abs]
    have h := (norm_le_pi_norm (V z-V center) i).trans (hOp V hV)
    exact h.trans (show supplementDyadic (-99) ≤ 1 from dyadicLe (show (-99 : ℤ) ≤ 0 by norm_num))
  have hWz (g : Fin 2) : |W z g-d.amplitude q g| ≤ supplementDyadic (-20) := by
    rw [← hW₀,← Real.norm_eq_abs]
    have h := (norm_le_pi_norm (W z-W center) g).trans (hOp W hW)
    exact h.trans (dyadicLe (by norm_num))
  exact ⟨haz,hVz,hWz,prescribedScaledWeightPositivity d hd q hq (a z) (τ k) v₀ (V z) (W z)
    haz (hTime k).1 (hTime k).2 hv₀ hw₀ hVz hWz⟩

end ForsytheCG
