module

public import RestartedCG.QuarticExampleEquilibriumStatement
public import RestartedCG.DerivativeTubeContinuation

@[expose] public section


open Set

namespace ForsytheCG

theorem perturbedFiniteInverse : PerturbedFiniteInverse := by
  intro E _ _ _ A A₀ B₀ c hc hB₀ hInv hPert
  let d := c * ‖A-A₀‖
  have hDen : 0 < 1 - d := sub_pos.mpr hPert
  have hCap (x : E) : ‖x‖ ≤ (c / (1 - d)) * ‖A x‖ := by
    have hstep : ‖x‖ ≤ c * ‖A x‖ + d * ‖x‖ := by
      have hDecomp : x = B₀ (A x) - B₀ ((A-A₀) x) := by simp [hInv]
      calc
        ‖x‖ = ‖B₀ (A x) - B₀ ((A-A₀) x)‖ := congrArg norm hDecomp
        _ ≤ ‖B₀ (A x)‖ + ‖B₀ ((A-A₀) x)‖ := norm_sub_le _ _
        _ ≤ c * ‖A x‖ + c * (‖A-A₀‖ * ‖x‖) := add_le_add
          ((B₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _)))
          (((B₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left ((A-A₀).le_opNorm x) hc.le))
        _ = _ := by dsimp only [d]; ring
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hDen).2
    linarith only [hstep, mul_comm d ‖x‖, mul_sub ‖x‖ 1 d, mul_one ‖x‖]
  have hInject : Function.Injective A := by
    intro x y hxy
    have hi := hCap (x-y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at hi
    exact sub_eq_zero.mp hi
  let C := (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℝ] E) hInject).toContinuousLinearEquiv
  have hCA (x : E) : C x = A x := rfl
  let B : E →L[ℝ] E := C.symm
  have hInvB (x : E) : B (A x) = x ∧ A (B x) = x := by
    rw [← hCA x, ← hCA (B x)]
    exact ⟨C.symm_apply_apply x, C.apply_symm_apply x⟩
  refine ⟨B, hInvB, ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hc.le hDen.le) fun x ↦ ?_⟩
  simpa only [(hInvB x).2] using hCap (B x)

private theorem mulDyadic (u v : ℤ) :
    supplementDyadic u * supplementDyadic v = supplementDyadic (u+v) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem ltDyadic {u v : ℤ} (h : u < v) : supplementDyadic u < supplementDyadic v :=
  zpow_lt_zpow_right₀ (by norm_num) h

private theorem leDyadic {u v : ℤ} (h : u ≤ v) : supplementDyadic u ≤ supplementDyadic v :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem posDyadic (u : ℤ) : 0 < supplementDyadic u := zpow_pos (by norm_num) _

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
theorem prescribedEquilibriumContinuation : PrescribedEquilibriumContinuation := by
  intro E _ _ _ qstar J J₁ B₀ z₁ z₂ P₀ D r U hB₀ hInv hDer hEq₁ hJBound hEq₂
  let c := 7 * P₀
  let δ := (2 * c)⁻¹
  let L := supplementDyadic 24100025
  have hc : 0 < c := mul_pos (by norm_num) (posDyadic _)
  have h2c : 0 < 2*c := mul_pos (by norm_num) hc
  have hδ : 0 < δ := inv_pos.mpr h2c
  have hD : 0 < D := posDyadic _
  have hL : 0 < L := posDyadic _
  have hTwoRestart : 2 * c = 14 * P₀ := by dsimp only [c]; ring
  have hSmall : L * r < δ := by
    change L*r < (2*c)⁻¹
    rw [← one_div]
    apply (lt_div_iff₀ h2c).2
    have hcUp : 2*c < supplementDyadic 18100004 := by
      rw [hTwoRestart, show supplementDyadic 18100004 = 16 * P₀ from by
        rw [show (16 : ℝ) = supplementDyadic 4 by norm_num [supplementDyadic], mulDyadic]; rfl]
      exact mul_lt_mul_of_pos_right (by norm_num) (posDyadic _)
    calc
      L*r * (2*c) < L*r * supplementDyadic 18100004 :=
        mul_lt_mul_of_pos_left hcUp (mul_pos hL (posDyadic _))
      _ = supplementDyadic (-307799971) := by dsimp only [L, r]; rw [mulDyadic, mulDyadic]; norm_num
      _ < 1 := by rw [← show supplementDyadic 0 = 1 from zpow_zero _]; exact ltDyadic (by norm_num)
  have hZcap : 2 * c * D < supplementDyadic 21100014 := by
    rw [hTwoRestart]
    calc
      14 * P₀ * D < 16 * P₀ * D := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (by norm_num) (posDyadic _)) hD
      _ = _ := by
        rw [show (16 : ℝ) = supplementDyadic 4 by norm_num [supplementDyadic]]
        dsimp only [P₀, D]
        rw [mulDyadic, mulDyadic]
        norm_num
  have hP2 : 1 + supplementDyadic 21100014 ≤ supplementDyadic 21100015 := by
    rw [show supplementDyadic 21100015 = 2 * supplementDyadic 21100014 by
      rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, mulDyadic]; rfl]
    have h := leDyadic (u := 0) (v := 21100014) (by norm_num)
    rw [show supplementDyadic 0 = 1 from zpow_zero _] at h
    linarith
  have hInvUnder (p : ℝ) (hp : ‖J p - J qstar‖ ≤ δ) :
      ∃ B : E →L[ℝ] E, (∀ x, B (J p x) = x ∧ J p (B x) = x) ∧ ‖B‖ ≤ 2*c := by
    have hProduct : c * ‖J p - J qstar‖ ≤ 1/2 := by
      calc
        _ ≤ c * δ := mul_le_mul_of_nonneg_left hp hc.le
        _ = _ := by dsimp only [δ]; field_simp [hc.ne']
    obtain ⟨B, hB, hnorm⟩ := perturbedFiniteInverse E (J p) (J qstar) B₀ c hc hB₀ hInv (by linarith)
    refine ⟨B, hB, hnorm.trans ?_⟩
    apply (div_le_iff₀ (show 0 < 1 - c * ‖J p - J qstar‖ by linarith)).2
    have hp := mul_le_mul_of_nonneg_left hProduct hc.le
    nlinarith only [hp]
  have hZ₁ (p : ℝ) (hp : p ∈ U) (hNear : ‖J p - J qstar‖ ≤ δ) : ‖z₁ p‖ < supplementDyadic 21100014 := by
    obtain ⟨B, hB, hnorm⟩ := hInvUnder p hNear
    have h := B.le_opNorm (J p (z₁ p))
    rw [(hB _).1] at h
    exact h.trans_lt ((mul_le_mul hnorm (hEq₁ p hp) (norm_nonneg _) h2c.le).trans_lt hZcap)
  have hJ₁ (p : ℝ) (hp : p ∈ U) (hNear : ‖J p - J qstar‖ ≤ δ) : ‖J₁ p‖ < L := by
    apply (hJBound p hp).trans_lt
    calc
      _ < D * (1 + supplementDyadic 21100014) :=
        mul_lt_mul_of_pos_left (by linarith [hZ₁ p hp hNear]) hD
      _ ≤ D * supplementDyadic 21100015 := mul_le_mul_of_nonneg_left hP2 hD.le
      _ = _ := by dsimp only [D, L]; rw [mulDyadic]; rfl
  intro q hq
  let p (s : ℝ) := qstar + (q-qstar)*s
  have hp0 : p 0 = qstar := by simp [p]
  have hp1 : p 1 = q := by dsimp only [p]; ring
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p s ∈ U := by
    have hqstar : qstar ∈ U := ⟨by linarith [posDyadic (-350000000)], by linarith [posDyadic (-350000000)]⟩
    have hpEq : p s = (1-s) • qstar + s • q := by simp only [p, smul_eq_mul]; ring
    rw [hpEq]
    exact (convex_Icc _ _) hqstar hq (sub_nonneg.mpr hs.2) hs.1 (by ring)
  let V (s : ℝ) := (q-qstar) • J₁ (p s)
  have hCurve (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (J ∘ p) (V s) s := by
    have hP : HasDerivAt p (q-qstar) s := by
      simpa only [p, id_eq, mul_one] using (((hasDerivAt_id s).const_mul (q-qstar)).const_add qstar)
    exact (hDer (p s) (hp s hs)).scomp s hP
  have hδq : |q-qstar| ≤ r := (abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  have hNear : ‖J q - J qstar‖ < δ := by
    have hDerBound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hDiff : ‖(J ∘ p) s - (J ∘ p) 0‖ ≤ δ) :
        ‖V s‖ ≤ L * r := by
      change ‖J (p s) - J (p 0)‖ ≤ δ at hDiff
      rw [hp0] at hDiff
      change ‖(q-qstar) • J₁ (p s)‖ ≤ L * r
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hJ₁ (p s) (hp s hs) hDiff).le hδq (abs_nonneg _) hL.le
    have hh := derivativeTubeContinuation (E →L[ℝ] E) (J ∘ p) V 1 δ (L*r) zero_le_one hδ
      (mul_nonneg hL.le (posDyadic _).le) (by simpa only [mul_one] using hSmall) hCurve hDerBound 1 ⟨zero_le_one, le_rfl⟩
    simpa only [Function.comp_apply, hp0, hp1] using hh
  obtain ⟨B, hB, hBnorm⟩ := perturbedFiniteInverse E (J q) (J qstar) B₀ c hc hB₀ hInv (by
    have h := mul_lt_mul_of_pos_left hNear hc
    have hhalf : c * δ = 1/2 := by dsimp only [δ]; field_simp [hc.ne']
    rw [hhalf] at h
    linarith)
  have hBN : ‖B‖ < 2*c := by
    apply hBnorm.trans_lt
    have hp := mul_lt_mul_of_pos_left hNear hc
    have he : c * δ = 1/2 := by dsimp only [δ]; field_simp [hc.ne']
    rw [he] at hp
    apply (div_lt_iff₀ (show 0 < 1 - c * ‖J q - J qstar‖ by linarith)).2
    nlinarith only [mul_lt_mul_of_pos_left hp hc]
  have hz₁ := hZ₁ q hq hNear.le
  refine ⟨⟨B, hB, hBN.trans_eq hTwoRestart⟩, hz₁.trans (ltDyadic (by norm_num)), ?_,
    (hJ₁ q hq hNear.le).trans (ltDyadic (by norm_num))⟩
  have hx := B.le_opNorm (J q (z₂ q))
  rw [(hB _).1] at hx
  apply hx.trans_lt
  calc
    _ ≤ (2*c) * (D * (1+‖z₁ q‖)^2) := mul_le_mul hBN.le (hEq₂ q hq) (norm_nonneg _) h2c.le
    _ ≤ (2*c * D) * (supplementDyadic 21100015)^2 := by
      rw [← mul_assoc]
      have h : 1 + ‖z₁ q‖ ≤ supplementDyadic 21100015 :=
        (show 1 + ‖z₁ q‖ ≤ 1 + supplementDyadic 21100014 by linarith).trans hP2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (mul_nonneg h2c.le hD.le)
    _ ≤ supplementDyadic 21100014 * (supplementDyadic 21100015)^2 :=
      mul_le_mul_of_nonneg_right hZcap.le (sq_nonneg _)
    _ = supplementDyadic 63300044 := by rw [pow_two, mulDyadic, mulDyadic]; norm_num
    _ < _ := ltDyadic (by norm_num)

end ForsytheCG
