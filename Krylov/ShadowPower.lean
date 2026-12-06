module
public import Krylov.ShadowLocal
public import Krylov.ShadowMesh
/-! Adaptation of RestartedCG.GeneralPeriodicShadowing. Local C¹ consistency
has exponent 1+β, and the block defects decay with rate exp(-βT). -/
@[expose] public section
namespace KrylovAnalysis
open ForsytheCG Set

private theorem periodicPhaseRepresentative {E : Type} (γ : ℝ → E) (T φ : ℝ)
    (hT : 0 < T) (hPer : Function.Periodic γ T) :
    ∃ φ₀ ∈ Icc (0 : ℝ) T, ∀ t, γ (t + φ₀) = γ (t + φ) := by
  let k : ℤ := ⌊φ / T⌋
  let φ₀ := φ - (k : ℝ) * T
  have hlo := (le_div_iff₀ hT).1 (Int.floor_le (φ / T))
  have hhi := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (φ / T))
  refine ⟨φ₀, ⟨sub_nonneg.mpr hlo, ?_⟩, fun t ↦ ?_⟩
  · dsimp only [φ₀, k]
    linarith only [hhi, add_mul (↑⌊φ / T⌋ : ℝ) 1 T, one_mul T]
  · have hEq : t + φ₀ = (t + φ) - k • T := by
      rw [zsmul_eq_mul]
      dsimp only [φ₀]
      ring
    rw [hEq]
    exact hPer.sub_zsmul_eq k

set_option maxHeartbeats 1000000 in
/-- Periodic shadowing with estimates uniform in the prescribed phase. -/
theorem uniformPowerShadowing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Set E) (G : E → E) (γ : ℝ → E) (T : ℝ)
    (F : ℕ → E → E) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U) (hT : 0 < T) (hPer : Function.Periodic γ T)
    (hODE : ∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) (hF : Consistency U G F β) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ φ : ℝ, ∃ z : ℕ → E, ∀ n ≥ N,
        z n ∈ U ∧ z (n+1) = F n (z n) ∧
        ‖z n - γ (Real.log ((n : ℝ) / N) + φ)‖ ≤ C * (n : ℝ) ^ (-η) := by
  classical
  obtain ⟨N₀, ρ, r, C, Q, hN₀, hGap, hρT, hρ1, hr, hC, hQ, hLip, hLocal⟩ :=
    localWithRate E U G γ T F β hβ hβ1 hU hG hT hPer hODE hF
  have hCut : Real.exp (-T) < ρ := (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hρT
  have hρ : 0 < ρ := (Real.exp_pos _).trans hρT
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  let d := min r (1 / (4 * Q * C))
  have hd : 0 < d := lt_min hr (by positivity)
  have hdr : d ≤ r := min_le_left _ _
  have hd' : 4 * Q * C * d ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 4 * Q * C by positivity)).1 (min_le_right r (1 / (4 * Q * C)))
    linarith only [hh, mul_comm d (4 * Q * C)]
  obtain ⟨nStar, htiny⟩ := tailSmall hβ (lt_min hd
    (show 0 < d / (16 * Q * C) by positivity))
  let NStar := max N₀ nStar
  have hNN : N₀ ≤ NStar := le_max_left _ _
  refine ⟨NStar, (show 1 ≤ N₀ by omega).trans hNN, ?_⟩
  intro N hN
  have hN' : N₀ ≤ N := hNN.trans hN
  have h2N : 2 ≤ N := hN₀.trans hN'
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsmall := htiny N ((le_max_right N₀ nStar).trans hN)
  have h1N := hsmall.trans (min_le_left _ _)
  let e := d / (2 * Q)
  let k := (1 / (2 * Q) : ℝ).toNNReal
  have hk : (k : ℝ) = 1 / (2 * Q) := Real.coe_toNNReal _ (by positivity)
  have hQc : (Q.toNNReal : ℝ) = Q := Real.coe_toNNReal Q hQ0.le
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hEN : 8 * C * ((N : ℝ)⁻¹ ^ β) ≤ e := by
    have hh := (le_div_iff₀ (show 0 < 16 * Q * C by positivity)).1
      (hsmall.trans (min_le_right _ _))
    dsimp only [e]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hh]
  have hNGap : 1 ≤ (N : ℝ) * (Real.exp T - 1) := hGap.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN') (sub_nonneg.2 (Real.one_le_exp hT.le)))
  let c := C * max d 1
  have hc : 0 ≤ c := mul_nonneg hC0.le (zero_le_one.trans (le_max_right _ _))
  let η := -Real.log ρ / T
  have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) hT
  let cFinal := (3*c + (C.toNNReal : ℝ)) * ((1 + 2 / (N : ℝ)) * ((N : ℝ) * Real.exp T) ^ η)
  have hcFinal : 0 ≤ cFinal := by dsimp only [cFinal]; positivity
  refine ⟨η, cFinal, hη, hcFinal, fun φ ↦ ?_⟩
  obtain ⟨φ₀, hφ₀, hPhase⟩ := periodicPhaseRepresentative γ T φ hT hPer
  obtain ⟨L, K, hK, hRight, hMaps⟩ := hLocal φ₀ hφ₀
  let b (j : ℕ) := ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
  let l (j : ℕ) := b (j + 1) - b j
  let B (j : ℕ) := indexedComposition F (b j) (l j)
  let p := γ φ₀
  let R (j : ℕ) := ((b j : ℝ)⁻¹) ^ β
  have hClock (j : ℕ) := harmonicPeriodBlockEstimates N T ρ h2N hT hCut hρ1 hNGap j
  have hR0 (j : ℕ) : 0 ≤ R j := Real.rpow_nonneg (hClock j).2.1.1 _
  have hinvR (j : ℕ) : (b j : ℝ)⁻¹ ≤ R j := inv_le_power (hClock j).2.1.1 (hClock j).2.1.2 hβ.le hβ1
  have hRN (j : ℕ) : R j ≤ d := (htiny (b j)
    (((le_max_right N₀ nStar).trans hN).trans (hClock j).1)).trans (min_le_left _ _)
  have hdec (j : ℕ) : R j ≤ (2 * ((N : ℝ)⁻¹)^β) * ρ^j :=
    powerMesh N j T β ρ h2N hT hβ hβ1 hρT.le
  have hP (j : ℕ) : ρ ^ j ≤ 1 := pow_le_one₀ hρ.le hρ1.le
  have hDef0 (j : ℕ) : ‖RestartedCG.shadowingDefect B L p j 0‖ ≤ e * ρ ^ j := by
    obtain ⟨_, _, _, _, hPre, _, hEnd⟩ := hClock j
    obtain ⟨hStates, _⟩ := hMaps N hN' j p (by simp [hr.le, p])
    have hBase := (hStates (l j) le_rfl).2
    let t := Real.log (((b j + l j : ℕ) : ℝ) / b j)
    let τ := eulerBlockTime (fun i : ℕ ↦ ((b j + i : ℕ) : ℝ)⁻¹) (l j)
    have hLog : |t - T| ≤ 3 * R j := by
      calc
        |t - T| ≤ |t - τ| + |τ - T| := abs_sub_le _ _ _
        _ ≤ R j + 2 * R j := add_le_add (by rw [abs_sub_comm]; exact (hPre (l j) le_rfl).trans (hinvR j)) (hEnd.trans (by gcongr; exact hinvR j))
        _ = _ := by ring
    have hArc : ‖γ (t + φ₀) - γ φ₀‖ ≤ C * |(t + φ₀) - (φ₀ + T)| := by
      simpa only [hPer φ₀, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal C hC0.le] using
        hLip.dist_le_mul (t + φ₀) (φ₀ + T)
    have hDiff : (t + φ₀) - (φ₀ + T) = t - T := by ring
    rw [hDiff] at hArc
    have hBound : ‖B j p - p‖ ≤ 4 * C * R j := by
      apply (norm_sub_le_norm_sub_add_norm_sub (B j p) (γ (t + φ₀)) p).trans
      have hA : ‖B j p - γ (t + φ₀)‖ ≤ C * R j := by simpa only [p, sub_self, norm_zero, zero_add] using hBase
      calc
        _ ≤ C * R j + C * (3 * R j) :=
          add_le_add hA (hArc.trans (mul_le_mul_of_nonneg_left hLog hC0.le))
        _ = _ := by ring
    change ‖B j (p + 0) - p - L 0‖ ≤ _
    rw [add_zero, map_zero, sub_zero]
    calc
      _ ≤ 4 * C * R j := hBound
      _ ≤ 4 * C * ((2 * ((N : ℝ)⁻¹)^β) * ρ ^ j) := mul_le_mul_of_nonneg_left (hdec j) (by positivity)
      _ = (8 * C * ((N : ℝ)⁻¹)^β) * ρ ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hEN (pow_nonneg hρ.le _)
  have hDefLip (j : ℕ) (x y : E) (hx : ‖x‖ ≤ d * ρ ^ j) (hy : ‖y‖ ≤ d * ρ ^ j) :
      ‖RestartedCG.shadowingDefect B L p j x - RestartedCG.shadowingDefect B L p j y‖ ≤
        (k : ℝ) * ‖x - y‖ := by
    let ball := Metric.closedBall (0 : E) (d * ρ ^ j)
    have hDer (v : E) (hv : v ∈ ball) : ∃ D : E →L[ℝ] E,
        HasFDerivWithinAt (RestartedCG.shadowingDefect B L p j) D ball v ∧ ‖D‖ ≤ (k : ℝ) := by
      have hvn : ‖v‖ ≤ d :=
        ((mem_closedBall_zero_iff.mp hv)).trans (mul_le_of_le_one_right hd.le (hP j))
      have hEq : p + v - γ φ₀ = v := by change p + v - p = v; abel
      have hvr : ‖p + v - γ φ₀‖ ≤ r := by rw [hEq]; exact hvn.trans hdr
      obtain ⟨_, D, hD, hDnorm⟩ := hMaps N hN' j (p + v) hvr
      have hD' : HasFDerivAt (B j) D (p + v) := hD
      have hComp : HasFDerivAt (fun w : E ↦ B j (p + w)) D v := by
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
          hD'.comp v ((hasFDerivAt_id v).const_add p)
      refine ⟨D - L, ((hComp.sub_const p).sub L.hasFDerivAt).hasFDerivWithinAt, ?_⟩
      rw [hEq] at hDnorm
      rw [hk]
      apply hDnorm.trans
      apply (le_div_iff₀ (show 0 < 2 * Q by positivity)).2
      have hCd := mul_le_mul_of_nonneg_left (add_le_add hvn (hRN j)) hC0.le
      have hMul := mul_le_mul_of_nonneg_right hCd (show 0 ≤ 2 * Q by positivity)
      nlinarith only [hMul, hd']
    let D (v : E) := if hv : v ∈ ball then Classical.choose (hDer v hv) else 0
    have hD (v : E) (hv : v ∈ ball) :
        HasFDerivWithinAt (RestartedCG.shadowingDefect B L p j) (D v) ball v ∧ ‖D v‖ ≤ (k : ℝ) := by
      simpa only [D, dif_pos hv] using Classical.choose_spec (hDer v hv)
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun v hv ↦ (hD v hv).1)
      (fun v hv ↦ (hD v hv).2) (convex_closedBall _ _)
      (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  have hContr : Q.toNNReal * k < 1 := by
    change ((Q.toNNReal * k : NNReal) : ℝ) < (1 : ℝ)
    rw [NNReal.coe_mul, hQc, hk]
    field_simp [hQ0.ne']
    norm_num
  have hSelf : (Q.toNNReal : ℝ) * (e + (k : ℝ) * d) ≤ d := by
    rw [hQc, hk]
    dsimp only [e]
    field_simp [hQ0.ne']
    <;> ring_nf <;> exact le_rfl
  obtain ⟨u, hu, huClose⟩ := RestartedCG.shadowingFixedPoint E B L p ρ d e Q.toNNReal k K
    hρ hρ1 hd.le he (by rwa [hQc]) hContr hSelf hRight hDef0 hDefLip
  have hInter (j n : ℕ) (hj : b j ≤ n) (hn : n < b (j + 1)) :
      let w := indexedComposition F (b j) (n - b j) (u j)
      w ∈ U ∧ dist w (γ (Real.log ((n : ℝ) / b j) + φ₀)) ≤ c * (ρ ^ j + R j) := by
    have huj : ‖u j - γ φ₀‖ ≤ r :=
      ((huClose j).trans (mul_le_of_le_one_right hd.le (hP j))).trans hdr
    obtain ⟨hStates, _⟩ := hMaps N hN' j (u j) huj
    have hidx : n - b j ≤ l j := Nat.sub_le_sub_right hn.le _
    obtain ⟨hs, he'⟩ := hStates (n - b j) hidx
    rw [Nat.add_sub_of_le hj] at he'
    refine ⟨hs, ?_⟩
    rw [dist_eq_norm]
    apply he'.trans
    have hterm := add_le_add
      ((huClose j).trans (mul_le_mul_of_nonneg_right (le_max_left d 1) (pow_nonneg hρ.le j)))
      (show R j ≤ max d 1 * R j from le_mul_of_one_le_left (hR0 j) (le_max_right _ _))
    calc
      _ ≤ C * (max d 1 * ρ ^ j + max d 1 * R j) := mul_le_mul_of_nonneg_left hterm hC0.le
      _ = _ := by dsimp only [c]; ring
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hfac : (N : ℝ)⁻¹ ^ β ≤ 1 :=
    Real.rpow_le_one (by positivity) ((inv_le_one₀ hNreal).2 hN1) hβ.le
  have hInter' (j n : ℕ) (hj : b j ≤ n) (hn : n < b (j+1)) :
      let w := indexedComposition F (b j) (n - b j) (u j)
      w ∈ U ∧ dist w (γ (Real.log ((n : ℝ) / b j) + φ₀)) ≤
        (3*c) * (ρ ^ j + (b j : ℝ)⁻¹) := by
    obtain ⟨hmem, hbound⟩ := hInter j n hj hn
    have hgeom : R j ≤ 2 * ρ^j := (hdec j).trans (by
      gcongr; exact mul_le_of_le_one_right (by norm_num) hfac)
    refine ⟨hmem, hbound.trans ?_⟩
    have hterm := mul_le_mul_of_nonneg_left hgeom hc
    have hinv : 0 ≤ c * (b j : ℝ)⁻¹ := by positivity
    nlinarith
  obtain ⟨_, z, hz⟩ := periodBlockOrbitRecovery E U γ F u N T ρ φ₀ (3*c) C.toNNReal
    h2N hT hNGap hCut hρ1 (by positivity) hPer hLip hu hInter'
  refine ⟨z, fun n hn ↦ ⟨(hz n hn).1, (hz n hn).2.1, ?_⟩⟩
  rw [← hPhase (Real.log ((n : ℝ) / N)), ← dist_eq_norm]
  simpa only [cFinal, η, mul_assoc] using (hz n hn).2.2

end KrylovAnalysis
