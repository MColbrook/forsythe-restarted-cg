module
public import Krylov.ShadowContract
public import Krylov.ShadowPower
public import Krylov.ShadowObservables

@[expose] public section
namespace KrylovAnalysis
open Filter Set ForsytheCG
open scoped Topology

/-- The full conclusion including observations uses the very same exact orbit
as the prescribed-phase estimate. -/
theorem fullShadowing : KrylovTheorems.FullShadowing := by
  intro E _ _ _ U G γ T α F hU hG hT hγ hODE hα hf
  let β := min α 1
  have hβ : 0 < β := lt_min hα zero_lt_one
  have hβ1 : β ≤ 1 := min_le_right _ _
  obtain ⟨M, hM, n₀, hn₀, hF⟩ := hf
  have hcons : Consistency U G F β := by
    refine ⟨M, hM, n₀, hn₀, fun n hn ↦ ⟨(hF n hn).1, fun x hx ↦ ?_⟩⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₀.trans hn
    have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
    have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _)
    have hineq : M / (n : ℝ) ^ (1+α) ≤ M * (((n : ℝ)⁻¹ ^ β) * (n : ℝ)⁻¹) := by
      rw [Real.rpow_add hnpos, Real.rpow_one, div_eq_mul_inv, mul_inv_rev,
        Real.inv_rpow hnpos.le]
      gcongr
    exact ⟨((hF n hn).2 x hx).1.trans hineq, ((hF n hn).2 x hx).2.trans hineq⟩
  obtain ⟨N₀, hN₀, ht⟩ := uniformPowerShadowing U G γ T F β hβ hβ1 hU hG hT hγ hODE hcons
  obtain ⟨r, L, _, hL, tube⟩ := periodicOrbitTubeBounds E U G γ T hU hG hT hγ hODE
  have hLip : LipschitzWith L.toNNReal γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa only [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal L (zero_le_one.trans hL)]
      using tube.orbit_lipschitz s t
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  obtain ⟨η, C, hη, hC, hphase⟩ := ht N hN
  refine ⟨η, C, hη, hC, fun φ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hphase φ
  let z (k : ℕ) := w (N+k)
  have hmem (k : ℕ) := hw (N+k) (Nat.le_add_right N k)
  have hshift : Tendsto (fun k : ℕ ↦ N+k) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hz : Tendsto (fun k ↦ dist (γ (logClock N k + φ)) (z k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by
      simpa using (((tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop.comp hshift)).const_mul C))
    rw [dist_comm, dist_eq_norm]
    simpa only [z, logClock, Nat.cast_add] using (hmem k).2.2
  have hpos := hN₀.trans hN
  have htube : ∀ᶠ k in atTop, z k ∈ U := .of_forall fun k ↦ (hmem k).1
  refine ⟨z, fun k ↦ ⟨(hmem k).1, ?_, (hmem k).2.2⟩, ?_, ?_, ?_⟩
  · simpa only [z, Nat.add_assoc] using (hmem k).2.1
  · have h := (observableLimits (Ψ := id) (Ψn := fun _ ↦ id) hpos hT hLip.continuous
      hγ (fun t ↦ (hODE t).1) htube hz continuousOn_id
        (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ .of_forall fun _ _ _ ↦
          by simpa only [id_eq, dist_self] using hε)).1
    simpa [limitSet] using h
  · simpa only [dist_eq_norm] using logShadowIncrements γ hLip hpos φ z hz
  · intro Y _ Ψ Ψn hc hu
    have hu' : TendstoUniformlyOn (fun k ↦ Ψn (N+k)) Ψ atTop U :=
      Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ hshift.eventually
        (Metric.tendstoUniformlyOn_iff.1 hu ε hε)
    exact observableLimits hpos hT hLip.continuous hγ (fun t ↦ (hODE t).1) htube hz hc hu'

end KrylovAnalysis
