module

public import RestartedCG.QuarticExampleFloquetErrorStatement
public import RestartedCG.QuadraticTaylorBounds

@[expose] public section


namespace ForsytheCG

private theorem mulDyadic (u v : ℤ) :
    supplementDyadic u * supplementDyadic v = supplementDyadic (u+v) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem leDyadic {u v : ℤ} (h : u ≤ v) : supplementDyadic u ≤ supplementDyadic v :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem posDyadic (u : ℤ) : 0 < supplementDyadic u := zpow_pos (by norm_num) _

set_option maxHeartbeats 1000000 in
theorem prescribedFloquetError : PrescribedFloquetError := by
  intro E _ _ F G R G' p p₁ B H H₁ H₁inv t K D δ A ht hB hH hI hInv hp hDiff hTaylor hG hDG hF hR
  have hK : 0 < K := posDyadic _
  have hD : 0 < D := posDyadic _
  have hδ : 0 < δ := posDyadic _
  have hOne : 1 ≤ K := by rw [← show supplementDyadic 0 = 1 from zpow_zero _]; exact leDyadic (by norm_num)
  have hδ1 : δ ≤ 1 := by rw [← show supplementDyadic 0 = 1 from zpow_zero _]; exact leDyadic (by norm_num)
  have hDK : D ≤ K := leDyadic (by norm_num)
  have hBK : ‖B‖ ≤ K := hB.trans (leDyadic (by norm_num))
  let Q (v : E) := G (p+v) - G p - A v
  let N (x : E) := H₁inv (Q (H x))
  let zErr := p+t • G p-p₁
  let L := H+t • (A*H)-H₁*(1+t • B)
  let W (x : E) := H₁inv ((t^2)⁻¹ • (zErr + L x) + R (p+H x))
  have hDiv : 0 < t^2 := pow_pos ht 2
  have hQuad := quadraticTaylorBounds E G G' p (K*δ) D (mul_nonneg hK.le hδ.le) hD.le hG hDG
  have hHcap (x : E) : ‖H x‖ ≤ K*‖x‖ := (H.le_opNorm x).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have hTube (x : E) (hx : ‖x‖ ≤ δ) : ‖H x‖ ≤ K*δ :=
    (hHcap x).trans (mul_le_mul_of_nonneg_left hx hK.le)
  have hL : ‖L‖ ≤ K * (1+‖B‖) * t^2 := by
    have hId : L = -(H₁-H-t • (A*H-H*B)) + t • ((H-H₁)*B) := by
      dsimp only [L]
      rw [mul_add, mul_one, mul_smul_comm, sub_mul, smul_sub, smul_sub]
      abel
    rw [hId]
    have hDiff' : ‖H-H₁‖ ≤ K*t := by rwa [norm_sub_rev]
    calc
      _ ≤ ‖H₁-H-t • (A*H-H*B)‖ + ‖t • ((H-H₁)*B)‖ := by
        simpa only [norm_neg] using norm_add_le (-(H₁-H-t • (A*H-H*B))) (t • ((H-H₁)*B))
      _ ≤ K*t^2 + t * ((K*t)*‖B‖) := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        exact add_le_add hTaylor (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hDiff' (norm_nonneg _))) ht.le)
      _ = _ := by ring
  have hL' (x : E) : ‖L x‖ ≤ K * (1+‖B‖) * t^2 * ‖x‖ :=
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hEq (x : E) (hx : ‖x‖ ≤ δ) : H₁inv (F (p+H x)-p₁) = (1+t • B) x + t • N x + t^2 • W x := by
    have he : zErr + L x + t • Q (H x) + t^2 • R (p+H x) +
        H₁ ((1+t • B) x) = F (p+H x)-p₁ := by
      rw [(hF (H x) (hTube x hx)).1]
      simp only [L, zErr, Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, smul_sub]
      abel
    rw [← he]
    simp only [N, W, map_add, map_smul, hInv, smul_add, smul_smul,
      mul_inv_cancel₀ hDiv.ne', one_smul]
    abel
  have hNcoef : K^3*D ≤ supplementDyadic 250000000 := by
    calc
      _ = supplementDyadic 243000000 := by
        dsimp only [K, D]
        rw [pow_succ, pow_two, mulDyadic, mulDyadic, mulDyadic]
        congr 1 <;> norm_num
      _ ≤ _ := leDyadic (by norm_num)
  have hRcoef : 4*K^3 ≤ supplementDyadic 410000000 := by
    calc
      _ = supplementDyadic 240000002 := by
        dsimp only [K]
        rw [pow_succ, pow_two, show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic],
          mulDyadic, mulDyadic, mulDyadic]
        congr 1 <;> norm_num
      _ ≤ _ := leDyadic (by norm_num)
  have hLcoef : K*(1+‖B‖) ≤ 2*K^2 := by
    calc
      _ ≤ K*(K+K) := mul_le_mul_of_nonneg_left (add_le_add hOne hBK) hK.le
      _ = _ := by ring
  have hKsq : K ≤ K^2 := by simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hOne hK.le
  have hNval (x : E) (hx : ‖x‖ ≤ δ) : ‖N x‖ ≤ supplementDyadic 250000000 * ‖x‖^2 := by
    calc
      _ ≤ K * (D * ‖H x‖^2) :=
        (H₁inv.le_opNorm _).trans (mul_le_mul hI (hQuad.1 _ (hTube x hx)) (norm_nonneg _) hK.le)
      _ ≤ K * (D * (K*‖x‖)^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hHcap x) 2) hD.le) hK.le
      _ = (K^3*D)*‖x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hNcoef (sq_nonneg _)
  have hNdiff (x y : E) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
      ‖N x-N y‖ ≤ supplementDyadic 250000000 * (‖x‖+‖y‖) * ‖x-y‖ := by
    change ‖H₁inv (Q (H x)) - H₁inv (Q (H y))‖ ≤ _
    rw [← map_sub]
    have hHx : ‖H x-H y‖ ≤ K*‖x-y‖ := by rw [← map_sub]; exact hHcap _
    calc
      _ ≤ K * (D * (‖H x‖+‖H y‖) * ‖H x-H y‖) := (H₁inv.le_opNorm _).trans
        (mul_le_mul hI (hQuad.2 _ _ (hTube x hx) (hTube y hy)) (norm_nonneg _) hK.le)
      _ ≤ K * (D * (K*‖x‖+K*‖y‖) * (K*‖x-y‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hHcap x) (hHcap y)) hD.le)
          hHx (norm_nonneg _) (mul_nonneg hD.le (add_nonneg (mul_nonneg hK.le (norm_nonneg _))
            (mul_nonneg hK.le (norm_nonneg _))))) hK.le
      _ = (K^3*D) * (‖x‖+‖y‖) * ‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNcoef (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  refine ⟨N, W, hEq, fun x hx ↦ ⟨hNval x hx, ?_⟩, fun x y hx hy ↦ ⟨hNdiff x y hx hy, ?_⟩⟩
  · have hrx := (hF (H x) (hTube x hx)).2
    have hLx := hL' x
    have hScaled : ‖(t^2)⁻¹ • (zErr+L x)‖ ≤ D^2 + K*(1+‖B‖)*‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDiv.le)]
      apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hp hLx))
        (inv_nonneg.mpr hDiv.le)).trans_eq
      field_simp [ht.ne'] <;> ring
    have hScaled' : ‖(t^2)⁻¹ • (zErr+L x)‖ ≤ K^2 + 2*K^2 := hScaled.trans (add_le_add
      (pow_le_pow_left₀ hD.le hDK 2) ((mul_le_mul_of_nonneg_right hLcoef (norm_nonneg _)).trans
        (mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) (hx.trans hδ1))))
    calc
      ‖W x‖ ≤ K * (K^2 + 2*K^2 + D) := (H₁inv.le_opNorm _).trans
        (mul_le_mul hI ((norm_add_le _ _).trans (add_le_add hScaled' hrx)) (norm_nonneg _) hK.le)
      _ ≤ K * (K^2 + 2*K^2 + K^2) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hDK.trans hKsq)) hK.le
      _ = 4*K^3 := by ring
      _ ≤ _ := hRcoef
  · have he : W x-W y = H₁inv ((t^2)⁻¹ • L (x-y) + (R (p+H x)-R (p+H y))) := by
      simp only [W, map_sub, map_add, map_smul, smul_sub, smul_add]
      abel
    rw [he]
    have hScaled : ‖(t^2)⁻¹ • L (x-y)‖ ≤ (2*K^2) * ‖x-y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDiv.le)]
      calc
        _ ≤ (t^2)⁻¹ * (K * (1+‖B‖) * t^2 * ‖x-y‖) :=
          mul_le_mul_of_nonneg_left (hL' _) (inv_nonneg.mpr hDiv.le)
        _ = K*(1+‖B‖)*‖x-y‖ := by field_simp [ht.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hLcoef (norm_nonneg _)
    have hRF : ‖R (p+H x)-R (p+H y)‖ ≤ K^2*‖x-y‖ := by
      have h := hR (H x) (H y) (hTube x hx) (hTube y hy)
      rw [← map_sub] at h
      calc
        _ ≤ D*‖H (x-y)‖ := h
        _ ≤ K*(K*‖x-y‖) := mul_le_mul hDK (hHcap _) (norm_nonneg _) hK.le
        _ = _ := by ring
    calc
      _ ≤ K*(2*K^2*‖x-y‖ + K^2*‖x-y‖) := (H₁inv.le_opNorm _).trans
        (mul_le_mul hI ((norm_add_le _ _).trans (add_le_add hScaled hRF)) (norm_nonneg _) hK.le)
      _ ≤ (4*K^3)*‖x-y‖ := by nlinarith only [mul_nonneg (pow_nonneg hK.le 3) (norm_nonneg (x-y))]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcoef (norm_nonneg _)

end ForsytheCG
