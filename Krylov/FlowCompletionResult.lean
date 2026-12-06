module
public import Krylov.FlowCompletionContract
public import Krylov.ShadowResult
public import Krylov.ShadowIncrementResult

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace KrylovAnalysis

theorem prescribedPhaseShadowing : KrylovTheorems.PrescribedPhaseShadowing := by
  intro E _ _ _ U G γ T α F hU hG hT hperiodic hode hα hF
  obtain ⟨N₀, hN₀, hex⟩ := fullShadowing E U G γ T α F hU hG hT hperiodic hode hα hF
  obtain ⟨M, hM, n₀, hn₀, hstep⟩ := hF
  obtain ⟨A, hA, increments⟩ := sharpIncrements E U G F γ T α hU hG hT hperiodic hode hα
    ⟨M, hM, n₀, hn₀, fun n hn x hx ↦ ((hstep n hn).2 x hx).1⟩
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  obtain ⟨η, C, hη, hC, phases⟩ := hex N hN
  refine ⟨η, C, hη, hC, fun φ ↦ ?_⟩
  obtain ⟨z, hz, hcluster, _, hobservable⟩ := phases φ
  let τ (k : ℕ) := Real.log (((N+k : ℕ) : ℝ) / N) + φ
  have hshift : Tendsto (fun k : ℕ ↦ N+k) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hclose : Tendsto (fun k ↦ ‖z k - γ (τ k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hz k).2.2) (by
      simpa using (((tendsto_rpow_neg_atTop hη).comp
        (tendsto_natCast_atTop_atTop.comp hshift)).const_mul C))
  exact ⟨z, hz, hcluster, ⟨A, hA, increments N z τ (fun k ↦ (hz k).2.1) hclose⟩, hobservable⟩

theorem nonconstantObservableInterval : KrylovTheorems.NonconstantObservableInterval := by
  intro E _ γ T Ψ hT hp hγ hΨ hn
  have hr : γ '' Icc 0 T = range γ := by
    simpa [Set.uIcc_of_le hT.le] using hp.image_uIcc hT.ne' 0
  let S := Ψ '' (γ '' Icc 0 T)
  have hc : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image hγ
  have hcont : ContinuousOn Ψ (γ '' Icc 0 T) := hr ▸ hΨ
  have hcomp : IsCompact S := hc.image_of_continuousOn hcont
  have hconn : IsConnected S :=
    ((isConnected_Icc hT.le).image γ hγ.continuousOn).image Ψ hcont
  have hinterval := eq_Icc_csInf_csSup_of_connected_bdd_closed hconn
    hcomp.bddBelow hcomp.bddAbove hcomp.isClosed
  obtain ⟨s, t, hst⟩ := hn
  have hmem (r : ℝ) : Ψ (γ r) ∈ Icc (sInf S) (sSup S) := by
    rw [← hinterval]
    exact ⟨γ r, hr ▸ mem_range_self r, rfl⟩
  have hs := hmem s
  have ht := hmem t
  exact ⟨sInf S, sSup S, by
    rcases lt_or_gt_of_ne hst with h | h
    · exact lt_of_le_of_lt hs.1 (lt_of_lt_of_le h ht.2)
    · exact lt_of_le_of_lt ht.1 (lt_of_lt_of_le h hs.2), hinterval⟩

#print axioms prescribedPhaseShadowing
#print axioms nonconstantObservableInterval

end KrylovAnalysis
