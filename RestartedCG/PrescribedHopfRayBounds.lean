module

public import RestartedCG.PrescribedHopfRayBoundsStatement

@[expose] public section


namespace ForsytheCG

private theorem dyadicPos (j : ℤ) : 0 < supplementDyadic j := zpow_pos (by norm_num) _
private theorem dyadicLe {i j : ℤ} (h : i ≤ j) : supplementDyadic i ≤ supplementDyadic j :=
  zpow_le_zpow_right₀ (by norm_num) h
private theorem dyadicLt {i j : ℤ} (h : i < j) : supplementDyadic i < supplementDyadic j :=
  zpow_lt_zpow_right₀ (by norm_num) h

private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i * supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem dyadicTwo (i : ℤ) : 2*supplementDyadic i = supplementDyadic (1+i) := by
  rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, dyadicMul]

set_option maxHeartbeats 750000 in
theorem prescribedHopfRayBounds : PrescribedHopfRayBounds := by
  unfold PrescribedHopfRayBounds
  intro D W p q
  have hOne (j : ℤ) (h : 0 ≤ j) : 1 ≤ supplementDyadic j :=
    (show supplementDyadic 0 = 1 from zpow_zero _).symm ▸ dyadicLe h
  have hArg : 1+supplementDyadic 21200000+W+supplementDyadic (-350000000) < p := by
    let A := supplementDyadic 21200000
    have h₀ : 1 ≤ A := hOne _ (by norm_num)
    have h₁ : W < A := dyadicLt (by norm_num)
    have h₂ : supplementDyadic (-350000000) ≤ A := dyadicLe (by norm_num)
    have he : p = 4*A := by
      change supplementDyadic 21200002 = 4 * supplementDyadic 21200000
      rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic],dyadicMul]
      congr 1 <;> norm_num
    change 1+A+W+supplementDyadic (-350000000) < p
    rw [he]
    linarith only [h₀,h₁,h₂]
  have hArg₂ : supplementDyadic 64000000+2 < q := by
    have he : q = 2*supplementDyadic 64000000 := by
      rw [dyadicTwo]
      change supplementDyadic 64000001 = _
      congr 1 <;> norm_num
    rw [he]
    have ht : 2 < supplementDyadic 64000000 :=
      (show supplementDyadic 1 = 2 from zpow_one _) ▸ dyadicLt (show (1 : ℤ) < 64000000 by norm_num)
    linarith only [ht]
  have hS : Real.sqrt (2*Real.pi) ≤ 3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  have hD : 0 < D := dyadicPos _
  have hW : 0 < W := dyadicPos _
  have hp : 0 < p := dyadicPos _
  have hq : 0 < q := dyadicPos _
  have hpq : p^2 ≤ q := by
    change supplementDyadic 21200002 ^ 2 ≤ supplementDyadic 64000001
    rw [pow_two,dyadicMul]
    exact dyadicLe (by norm_num)
  have hpp : p ≤ q := dyadicLe (by norm_num)
  have hW₁ : 1 ≤ W := hOne _ (by norm_num)
  have hqW : p ≤ q*W := hpp.trans (le_mul_of_one_le_right hq.le hW₁)
  have hPos : 0 ≤ D*(p^2+q)*W + 2*D*p :=
    add_nonneg (mul_nonneg (mul_nonneg hD.le (add_nonneg (sq_nonneg _) hq.le)) hW.le)
      (mul_nonneg (mul_nonneg (by norm_num) hD.le) hp.le)
  have hProd : D*(p^2+q)*W + 2*D*p ≤ 4*(D*q*W) := by
    have he₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hpq q) hD.le) hW.le
    have he₂ := mul_le_mul_of_nonneg_left hqW (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD.le)
    linarith only [he₁, he₂]
  have hAtLeast : 1 ≤ D*q*W := by
    have hD₁ : 1 ≤ D := hOne _ (by norm_num)
    have hq₁ : 1 ≤ q := hOne _ (by norm_num)
    have hDq : 1 ≤ D*q := by simpa only [one_mul] using mul_le_mul hD₁ hq₁ zero_le_one hD.le
    exact hDq.trans
      (le_mul_of_one_le_right (mul_nonneg hD.le hq.le) hW₁)
  refine ⟨hArg,hArg₂,?_,?_⟩
  · calc
      _ ≤ 3*(4*(D*q*W))+2 := add_le_add (mul_le_mul hS hProd hPos (by norm_num)) le_rfl
      _ ≤ 16*(D*q*W) := by linarith only [hAtLeast]
      _ = supplementDyadic 67030017 := by
        change 16*(supplementDyadic 3000010*supplementDyadic 64000001*supplementDyadic 30002) = _
        rw [show (16 : ℝ) = supplementDyadic 4 by norm_num [supplementDyadic],
          dyadicMul,dyadicMul,dyadicMul]
        congr 1 <;> norm_num
      _ < _ := dyadicLt (by norm_num)
  · calc
      _ ≤ 4*(D*W^2) := mul_le_mul_of_nonneg_right (hS.trans (by norm_num)) (mul_nonneg hD.le (sq_nonneg _))
      _ = supplementDyadic 3060016 := by
        change 4*(supplementDyadic 3000010*supplementDyadic 30002^2) = _
        rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic],
          pow_two,dyadicMul,dyadicMul,dyadicMul]
        congr 1 <;> norm_num
      _ < _ := dyadicLt (by norm_num)

set_option maxHeartbeats 850000 in
theorem prescribedHopfIntegrandSecondBound : PrescribedHopfIntegrandSecondBound := by
  intro X E Z _ _ _ _ _ _ φ₁ φ₂ W₁ J₁ J₂ W D w p q hφ hφ₂ hW₁ hW hJ₁ hJ₂ u v hu hv
  have hd : 0 ≤ D := (dyadicPos _).le
  have hw : 0 ≤ w := (dyadicPos _).le
  have hp : 0 ≤ p := (dyadicPos _).le
  have hq : 0 ≤ q := (dyadicPos _).le
  have hCap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) (a b : ℝ) (ha : 0 ≤ a)
      (hL : ‖L‖ ≤ a) (hx : ‖x‖ ≤ b) : ‖L x‖ ≤ a*b :=
    (L.le_opNorm _).trans (mul_le_mul hL hx (norm_nonneg _) ha)
  have hx (x : X) (h : ‖x‖ ≤ 1) : ‖φ₁ x‖ ≤ p := by simpa only [mul_one] using hCap φ₁ x p 1 hp hφ h
  have hwx (x : X) (h : ‖x‖ ≤ 1) : ‖W₁ x‖ ≤ 1 := by simpa only [mul_one] using hCap W₁ x 1 1 zero_le_one hW₁ h
  have hxy : ‖φ₂ u v‖ ≤ q := by
    simpa only [mul_one] using hCap (φ₂ u) v q 1 hq (hφ₂ u hu) hv
  have hA : ‖J₂ (φ₁ v) (φ₁ u) W‖ ≤ D*p*p*w := hCap _ W _ _ (mul_nonneg (mul_nonneg hd hp) hp)
    (hCap _ (φ₁ u) _ _ (mul_nonneg hd hp) ((hJ₂ _).trans (mul_le_mul_of_nonneg_left (hx v hv) hd))
      (hx u hu)) hW
  have hB : ‖J₁ (φ₂ u v) W‖ ≤ D*q*w := hCap _ W _ _ (mul_nonneg hd hq)
    (hCap _ _ _ _ hd hJ₁ hxy) hW
  have hC (x y : X) (h₁ : ‖x‖ ≤ 1) (h₂ : ‖y‖ ≤ 1) : ‖J₁ (φ₁ x) (W₁ y)‖ ≤ D*p := by
    simpa only [mul_one] using hCap _ (W₁ y) _ 1 (mul_nonneg hd hp)
      (hCap _ _ _ _ hd hJ₁ (hx x h₁)) (hwx y h₂)
  calc
    _ ≤ ‖J₂ (φ₁ v) (φ₁ u) W‖ + ‖J₁ (φ₂ u v) W‖ +
          ‖J₁ (φ₁ u) (W₁ v)‖ + ‖J₁ (φ₁ v) (W₁ u)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ D*p*p*w + D*q*w + D*p + D*p := add_le_add
      (add_le_add (add_le_add hA hB) (hC u v hu hv)) (hC v u hv hu)
    _ = _ := by ring

end ForsytheCG
