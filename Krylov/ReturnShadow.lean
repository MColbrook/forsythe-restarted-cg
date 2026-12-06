module
public import RestartedCG.RealMonodromyRightInverse
public import RestartedCG.ShadowingFixedPoint

@[expose] public section
namespace KrylovAnalysis
open RestartedCG ForsytheCG Filter Set
open scoped Topology

/-- Scaling the linearisation allows the dichotomy radius to be chosen inside
any prescribed interval of positive radii. -/
theorem rightInverseBetween {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (L : E →L[ℝ] E) {θ ρ : ℝ}
    (hθ : 0 < θ) (hlt : θ < ρ) :
    ∃ σ : ℝ, θ < σ ∧ σ < ρ ∧ ∃ K : ShadowingSequence E →L[ℝ] ShadowingSequence E,
      ∀ f j, shadowingCoordinate σ (K f) (j+1) - L (shadowingCoordinate σ (K f) j) =
        shadowingCoordinate σ f j := by
  have hρ := hθ.trans hlt
  obtain ⟨a,K,ha,ha1,hK⟩ := realMonodromyRightInverse E (ρ⁻¹ • L) (θ/ρ)
    (div_nonneg hθ.le hρ.le) ((div_lt_one hρ).2 hlt)
  refine ⟨ρ*a, (div_lt_iff₀ hρ).1 ha |> fun h ↦ by simpa [mul_comm] using h,
    mul_lt_of_lt_one_right hρ ha1, ρ⁻¹ • K, ?_⟩
  intro f j
  have h := congrArg (fun x : E ↦ ρ^j • x) (hK f j)
  simp only [shadowingCoordinate, smul_sub, smul_apply, smul_smul,
    map_smul, lp.coeFn_smul, Pi.smul_apply, mul_pow, pow_succ] at h ⊢
  convert h using 1
  congr 2 <;> field_simp

/-- Supplement, fixed-point shadowing for maps approaching a common limiting map.
The constants are chosen before the perturbation size and starting index. -/
theorem returnShadowing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Set E) (Φ : E → E) (p : E) (θ ρ : ℝ)
    (hU : IsOpen U) (hp : p ∈ U) (hΦ : ContDiffOn ℝ 1 Φ U) (hfixed : Φ p = p)
    (hθ : 0 < θ) (hlt : θ < ρ) (hρ : ρ < 1) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (M : ℝ) (B : ℕ → E → E) (j₀ : ℕ), 0 < M →
      (∀ j ≥ j₀, ContDiffOn ℝ 1 (B j) U ∧ ∀ x ∈ U,
        ‖B j x - Φ x‖ ≤ M * θ^j ∧ ‖fderiv ℝ (B j) x - fderiv ℝ Φ x‖ ≤ M * θ^j) →
      M * θ^j₀ ≤ ε → ∃ x : ℕ → E, ∀ j : ℕ,
        x j ∈ U ∧ x (j+1) = B (j₀+j) (x j) ∧ ‖x j - p‖ ≤ C * (M * θ^j₀) * ρ^j := by
  let _ := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ Φ p
  obtain ⟨σ, hθσ, hσρ, K, hK⟩ := rightInverseBetween L hθ hlt
  have hσ := hθ.trans hθσ
  have hσ1 := hσρ.trans hρ
  let Q := max 1 ‖K‖
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_left _ _)
  let c := 1/(4*Q)
  have hc : 0 < c := by dsimp [c]; positivity
  have hD : ContinuousAt (fderiv ℝ Φ) p :=
    ((hΦ.fderiv_of_isOpen hU (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn.continuousAt
      (hU.mem_nhds hp))
  have hn : U ∩ ((fderiv ℝ Φ) ⁻¹' Metric.ball L c) ∈ 𝓝 p :=
    inter_mem (hU.mem_nhds hp) (hD (Metric.ball_mem_nhds L hc))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 hn
  let r := d/2
  have hr : 0 < r := half_pos hd
  have hwithin (v : E) (hv : ‖v‖ ≤ r) :
      p+v ∈ U ∧ ‖fderiv ℝ Φ (p+v) - L‖ ≤ c := by
    have hin := hball (show p+v ∈ Metric.ball p d by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv.trans_lt (half_lt_self hd))
    exact ⟨hin.1, by simpa only [dist_eq_norm] using (Metric.mem_ball.1 hin.2).le⟩
  refine ⟨2*Q, min c (r/(2*Q)), by positivity, lt_min hc (by positivity), ?_⟩
  intro M B j₀ hM hB hsmall
  let e := M * θ^j₀
  let R := 2*Q*e
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRr : R ≤ r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*Q)).1 (hsmall.trans (min_le_right _ _))
    simpa [R, e, mul_comm, mul_left_comm, mul_assoc] using hh
  have hj (j : ℕ) : M * θ^(j₀+j) = e * θ^j := by simp [e, pow_add, mul_assoc]
  have hbound (j : ℕ) : M * θ^(j₀+j) ≤ c := by
    rw [hj]
    exact (mul_le_of_le_one_right he (pow_le_one₀ hθ.le ((hlt.trans hρ).le))).trans
      (hsmall.trans (min_le_left _ _))
  let Bs (j : ℕ) := B (j₀+j)
  have hzero (j : ℕ) : ‖shadowingDefect Bs L p j 0‖ ≤ e * σ ^ j := by
    have h := ((hB (j₀+j) (Nat.le_add_right _ _)).2 p hp).1
    rw [hfixed, hj] at h
    simpa [shadowingDefect, Bs] using h.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le hθσ.le _) he)
  have hcoef : ((2*c).toNNReal : ℝ) = 2*c := Real.coe_toNNReal _ (by positivity)
  have hQcoe : (Q.toNNReal : ℝ) = Q := Real.coe_toNNReal _ hQ.le
  have hLips (j : ℕ) (x y : E) (hx : ‖x‖ ≤ R*σ^j) (hy : ‖y‖ ≤ R*σ^j) :
      ‖shadowingDefect Bs L p j x - shadowingDefect Bs L p j y‖ ≤
        ((2*c).toNNReal : ℝ) * ‖x-y‖ := by
    let ball := Metric.closedBall (0 : E) (R*σ^j)
    let D (v : E) := fderiv ℝ (Bs j) (p+v) - L
    have hder (v : E) (hv : v ∈ ball) :
        HasFDerivWithinAt (shadowingDefect Bs L p j) (D v) ball v ∧ ‖D v‖ ≤ 2*c := by
      have hv' := hwithin v (((mem_closedBall_zero_iff.1 hv).trans
        (mul_le_of_le_one_right hR (pow_le_one₀ hσ.le hσ1.le))).trans hRr)
      have hAt := (((hB (j₀+j) (Nat.le_add_right _ _)).1.contDiffAt
        (hU.mem_nhds hv'.1)).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp : HasFDerivAt (fun v ↦ Bs j (p+v)) (fderiv ℝ (Bs j) (p+v)) v := by
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def, Bs] using
          hAt.comp v ((hasFDerivAt_id v).const_add p)
      refine ⟨((hcomp.sub_const p).sub L.hasFDerivAt).hasFDerivWithinAt, ?_⟩
      apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ Φ (p+v)) _).trans
      have hb := (((hB (j₀+j) (Nat.le_add_right _ _)).2 (p+v) hv'.1).2.trans (hbound j))
      simpa only [two_mul] using add_le_add hb hv'.2
    rw [hcoef]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun v hv ↦ (hder v hv).1)
      (fun v hv ↦ (hder v hv).2) (convex_closedBall _ _) (mem_closedBall_zero_iff.2 hy)
      (mem_closedBall_zero_iff.2 hx)
  have hhalf : Q * (2*c) = 1/2 := by dsimp [c]; field_simp; ring
  have hcontract : Q.toNNReal * (2*c).toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, hQcoe, hcoef, hhalf]; norm_num
  have hself : (Q.toNNReal : ℝ) * (e + ((2*c).toNNReal : ℝ)*R) ≤ R := by
    rw [hQcoe, hcoef, mul_add, ← mul_assoc Q (2*c) R, hhalf]; dsimp [R]; linarith
  obtain ⟨x, hstep, hdist⟩ := shadowingFixedPoint E Bs L p σ R e Q.toNNReal
    (2*c).toNNReal K hσ hσ1 hR he (by rw [hQcoe]; exact le_max_right _ _) hcontract hself hK hzero hLips
  refine ⟨x, fun j ↦ ⟨?_, hstep j, (hdist j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hσ.le hσρ.le _) hR)⟩⟩
  have hb := hwithin (x j - p) ((hdist j).trans
    ((mul_le_of_le_one_right hR (pow_le_one₀ hσ.le hσ1.le)).trans hRr))
  simpa only [show p + (x j - p) = x j by abel] using hb.1

end KrylovAnalysis
