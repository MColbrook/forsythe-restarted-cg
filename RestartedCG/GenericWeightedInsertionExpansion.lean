module

public import RestartedCG.GenericWeightedInsertionExpansionStatement
public import RestartedCG.GenericWeightedReturnFromAnalyticFactors
public import RestartedCG.AnalyticInsertionJet

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

theorem genericWeightedInsertionExpansion : GenericWeightedInsertionExpansion := by
  intro m q₀ z₀ F pure multiplier g base scaled raw hF hpure hMult hG hPureReturn hExt hFace
  let Point := GenericWeightedPoint m
  have hScaled : AnalyticAt ℝ scaled base := analyticAt_id.prod (analyticAt_snd.pow 2)
  have hS0 : scaled base = (base, 0) := by simp [scaled, base]
  have hLimit : Tendsto scaled (𝓝 base) (𝓝 (base, (0 : ℝ))) := by
    rw [← hS0]
    exact hScaled.continuousAt
  have hInsert : Tendsto (fun y : ℝ × GenericWeightedState m ↦ (y, (0 : ℝ)))
      (𝓝 (q₀, z₀)) (𝓝 base) := continuousAt_id.prodMk continuousAt_const
  have hFirst : AnalyticAt ℝ (fun x : Point × ℝ ↦ (F x).1) (base, 0) :=
    analyticAt_fst.comp hF
  have hMid : AnalyticAt ℝ (fun x : Point × ℝ ↦ (F x).2.1) (base, 0) :=
    analyticAt_fst.comp (analyticAt_snd.comp hF)
  obtain ⟨JA, hJA, hJAeq, _⟩ := analyticInsertionJet Point (fun x ↦ (F x).1) base hFirst
  choose JC hJC hJCeq hJCderiv using fun j : Fin m ↦
    analyticInsertionJet Point (fun x ↦ (F x).2.1 j) base ((analyticAt_pi_iff.mp hMid) j)
  let M (x : Point) (h : Fin 2) := multiplier (scaled x) h
  have hM : AnalyticAt ℝ M base := by
    have h := hMult
    rw [← hS0] at h
    exact h.comp hScaled
  choose HM hHM hHMeq hHMderiv using fun h : Fin 2 ↦
    analyticInsertionJet (ℝ × GenericWeightedState m)
      (fun x ↦ M x h) (q₀, z₀) ((analyticAt_pi_iff.mp hM) h)
  let factors (x : Point) : GenericWeightedState m :=
    ((pure x).1 + x.2 * JA (scaled x),
      fun j ↦ (pure x).2 j + JC j (scaled x),
      fun h ↦ x.1.2.2.2 h * HM h x)
  have hFactors : AnalyticAt ℝ factors base := by
    have hA' : AnalyticAt ℝ JA (scaled base) := by rw [hS0]; exact hJA
    have hC' (j : Fin m) : AnalyticAt ℝ (JC j) (scaled base) := by rw [hS0]; exact hJC j
    have hE : AnalyticAt ℝ (fun x : Point ↦ x.1.2.2.2) base :=
      analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
    exact ((analyticAt_fst.comp hpure).add (analyticAt_snd.mul (hA'.comp hScaled))).prod
      ((AnalyticAt.pi fun j ↦ ((analyticAt_pi_iff.mp (analyticAt_snd.comp hpure)) j).add
        ((hC' j).comp hScaled)).prod
        (AnalyticAt.pi fun h ↦ ((analyticAt_pi_iff.mp hE) h).mul (hHM h)))
  have hFactorsFace : ∀ᶠ y in 𝓝 (q₀, z₀), factors (y, 0) = g y := by
    have hDC : ∀ᶠ x in 𝓝 base, ∀ j, HasDerivAt (fun r ↦ (F (x, r)).2.1 j) (JC j (x, 0)) 0 :=
      eventually_all.mpr hJCderiv
    filter_upwards [hFace, hInsert.eventually hDC, eventually_all.mpr hHMderiv] with y hy hdc hdm
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa only [factors, zero_mul, add_zero] using hy.1
    · funext j
      have hj := (hdc j).unique (hy.2.1 j)
      change (pure (y, 0)).2 j + JC j ((y, 0), (0:ℝ)^2) = _
      rw [zero_pow (by norm_num : (2:ℕ) ≠ 0), hj]
      ring
    · funext h
      obtain ⟨_, dM, hdM, hD⟩ := hy.2.2 h
      have hj := (hdm h).unique hdM
      change y.2.2.2 h * HM h (y, 0) = _
      rw [hj]
      exact hD
  apply genericWeightedReturnFromAnalyticFactors m q₀ z₀ raw factors g hFactors hG hFactorsFace
  have hProj : Tendsto (Prod.fst : Point → ℝ × GenericWeightedState m)
      (𝓝 base) (𝓝 (q₀, z₀)) := continuousAt_fst
  filter_upwards [hPureReturn, hLimit.eventually hExt, hLimit.eventually hJAeq,
      hLimit.eventually (eventually_all.mpr hJCeq), eventually_all.mpr hHMeq,
      hProj.eventually (hFace.mono (fun y hy ↦ fun h ↦ (hy.2.2 h).1))] with
      x hp he ha hu hm hf
  obtain ⟨y,t⟩ := x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (F ((y,t), t^2)).1 = y.2.1 + t * ((pure (y,t)).1 + t * JA ((y,t), t^2))
    change (F ((y,t), t^2)).1 = (F ((y,t), 0)).1 + t^2 * JA ((y,t), t^2) at ha
    rw [ha, hp.1]
    ring
  · funext j
    change (F ((y,t), t^2)).2.1 j =
      t * y.2.2.1 j + t^2 * ((pure (y,t)).2 j + JC j ((y,t), t^2))
    have hj := hu j
    change (F ((y,t), t^2)).2.1 j = (F ((y,t), 0)).2.1 j + t^2 * JC j ((y,t), t^2) at hj
    rw [hj, hp.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · funext h
    change (F ((y,t), t^2)).2.2 h =
      t^2 * y.2.2.2 h + t^3 * (y.2.2.2 h * HM h (y,t))
    have hh := he h
    have hmh := hm h
    change (F ((y,t), t^2)).2.2 h = t^2 * y.2.2.2 h * M (y,t) h at hh
    have h0 : M (y, 0) h = 1 := by
      simpa only [M, scaled, zero_pow (by norm_num : (2:ℕ) ≠ 0)] using hf h
    rw [hh, hmh, h0]
    ring

end RestartedCG
