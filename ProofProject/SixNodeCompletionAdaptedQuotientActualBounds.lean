module

public import ProofProject.SixNodeCompletionExceptionalTailEnergy

@[expose] public section


/-!
# Actual endpoint-uniform bounds for adapted quotient

This file begins the discharge of the three source estimates retained
by `SixNodeUpperExceptionalFaceCoefficientAndQuotientActualData` and its reflected analogue.
The first estimate is the adapted quotient: after deleting the exceptional endpoint,
the remaining face-nodal evaluation at the moving pivot contains the full
endpoint-safe pivot factor. The constants below are explicit and uniform on
the exact closed lower/upper root rectangles.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- Upper-face form of `D_J(theta) = d_theta u_theta` from the adapted quotient, including the separated-root denominator in the root-gap identity. -/
theorem abs_upperExceptional_faceNodal_div_rootGap_le_pivotDissipation
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (mu 1) (mu 2))
    (hsigma : sigma ∈ Icc (mu 3) (mu 4)) :
    |(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval rho / (sigma - rho)| ≤
      (((mu 2 - mu 0) * (mu 3 - mu 1) * (mu 5 - mu 1)) /
          (mu 3 - mu 2)) *
        sixNodeLowerRootGapWeight mu rho := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval :
      (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 4 mu)).eval rho =
        (rho - mu 0) * (rho - mu 1) * (rho - mu 2) *
          (rho - mu 3) * (rho - mu 5) := by
    have hface : sixNodeFaceSpectrum 4 mu =
        ![mu 0, mu 1, mu 2, mu 3, mu 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hface, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  have hgap : 0 < mu 3 - mu 2 := sub_pos.mpr h23
  have hsep : mu 3 - mu 2 ≤ sigma - rho := by
    linarith [hrho.2, hsigma.1]
  have hsepPos : 0 < sigma - rho := hgap.trans_le hsep
  have h0 : 0 ≤ rho - mu 0 := by linarith [h01, hrho.1]
  have h1 : 0 ≤ rho - mu 1 := sub_nonneg.mpr hrho.1
  have h2 : rho - mu 2 ≤ 0 := sub_nonpos.mpr hrho.2
  have h3 : rho - mu 3 ≤ 0 := by linarith [hrho.2, h23]
  have h5 : rho - mu 5 ≤ 0 := by
    linarith [hrho.2, h23, h34, h45]
  have hd : 0 ≤ sixNodeLowerRootGapWeight mu rho := by
    exact mul_nonneg (sub_nonneg.mpr hrho.1) (sub_nonneg.mpr hrho.2)
  have hr0 : 0 ≤ rho - mu 0 := h0
  have hr3 : 0 ≤ mu 3 - rho := by linarith [hrho.2, h23]
  have hr5 : 0 ≤ mu 5 - rho := by
    linarith [hrho.2, h23, h34, h45]
  have hR0 : 0 ≤ mu 2 - mu 0 := by linarith [h01, h12]
  have hR3 : 0 ≤ mu 3 - mu 1 := by linarith [h12, h23]
  have hR5 : 0 ≤ mu 5 - mu 1 := by
    linarith [h12, h23, h34, h45]
  have hr0Le : rho - mu 0 ≤ mu 2 - mu 0 := by linarith [hrho.2]
  have hr3Le : mu 3 - rho ≤ mu 3 - mu 1 := by linarith [hrho.1]
  have hr5Le : mu 5 - rho ≤ mu 5 - mu 1 := by linarith [hrho.1]
  let d := sixNodeLowerRootGapWeight mu rho
  let R := (mu 2 - mu 0) * (mu 3 - mu 1) * (mu 5 - mu 1)
  let numerator :=
    (rho - mu 0) * (rho - mu 1) * (mu 2 - rho) *
      (mu 3 - rho) * (mu 5 - rho)
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (mul_nonneg hR0 hR3) hR5
  have hnum : 0 ≤ numerator := by
    dsimp only [numerator]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg h0 (sub_nonneg.mpr hrho.1))
          (sub_nonneg.mpr hrho.2)) hr3) hr5
  have hresidual :
      (rho - mu 0) * (mu 3 - rho) * (mu 5 - rho) ≤ R := by
    dsimp only [R]
    gcongr
  have hnumLe : numerator ≤ d * R := by
    dsimp only [numerator, d, sixNodeLowerRootGapWeight]
    calc
      (rho - mu 0) * (rho - mu 1) * (mu 2 - rho) *
            (mu 3 - rho) * (mu 5 - rho) =
          ((rho - mu 1) * (mu 2 - rho)) *
            ((rho - mu 0) * (mu 3 - rho) * (mu 5 - rho)) := by ring
      _ ≤ ((rho - mu 1) * (mu 2 - rho)) * R := by
        exact mul_le_mul_of_nonneg_left hresidual hd
  rw [heval, abs_div, abs_of_pos hsepPos]
  simp only [abs_mul, abs_of_nonneg h0, abs_of_nonneg h1,
    abs_of_nonpos h2, abs_of_nonpos h3, abs_of_nonpos h5]
  have habsNumerator :
      (rho - mu 0) * (rho - mu 1) * -(rho - mu 2) *
          -(rho - mu 3) * -(rho - mu 5) = numerator := by
    dsimp only [numerator]
    ring
  rw [habsNumerator]
  calc
    numerator / (sigma - rho) ≤ numerator / (mu 3 - mu 2) :=
      div_le_div_of_nonneg_left hnum hgap hsep
    _ ≤ (d * R) / (mu 3 - mu 2) := by
      exact div_le_div_of_nonneg_right hnumLe hgap.le
    _ = (R / (mu 3 - mu 2)) * d := by ring

/-- Order-reflected bound on the upper-gap pivot factor. -/
theorem abs_lowerExceptional_faceNodal_div_rootGap_le_pivotDissipation
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (mu 1) (mu 2))
    (hsigma : sigma ∈ Icc (mu 3) (mu 4)) :
    |-(Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval sigma / (sigma - rho)| ≤
      (((mu 4 - mu 0) * (mu 4 - mu 2) * (mu 5 - mu 3)) /
          (mu 3 - mu 2)) *
        sixNodeUpperRootGapWeight mu sigma := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval :
      (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum 1 mu)).eval sigma =
        (sigma - mu 0) * (sigma - mu 2) * (sigma - mu 3) *
          (sigma - mu 4) * (sigma - mu 5) := by
    have hface : sixNodeFaceSpectrum 1 mu =
        ![mu 0, mu 2, mu 3, mu 4, mu 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hface, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  have hgap : 0 < mu 3 - mu 2 := sub_pos.mpr h23
  have hsep : mu 3 - mu 2 ≤ sigma - rho := by
    linarith [hrho.2, hsigma.1]
  have hsepPos : 0 < sigma - rho := hgap.trans_le hsep
  have h0 : 0 ≤ sigma - mu 0 := by
    linarith [h01, h12, h23, hsigma.1]
  have h2 : 0 ≤ sigma - mu 2 := by linarith [h23, hsigma.1]
  have h3 : 0 ≤ sigma - mu 3 := sub_nonneg.mpr hsigma.1
  have h4 : sigma - mu 4 ≤ 0 := sub_nonpos.mpr hsigma.2
  have h5 : sigma - mu 5 ≤ 0 := by linarith [hsigma.2, h45]
  have hd : 0 ≤ sixNodeUpperRootGapWeight mu sigma := by
    exact mul_nonneg (sub_nonneg.mpr hsigma.1) (sub_nonneg.mpr hsigma.2)
  have hr0 : 0 ≤ sigma - mu 0 := h0
  have hr2 : 0 ≤ sigma - mu 2 := h2
  have hr5 : 0 ≤ mu 5 - sigma := by linarith [hsigma.2, h45]
  have hR0 : 0 ≤ mu 4 - mu 0 := by
    linarith [h01, h12, h23, h34]
  have hR2 : 0 ≤ mu 4 - mu 2 := by linarith [h23, h34]
  have hR5 : 0 ≤ mu 5 - mu 3 := by linarith [h34, h45]
  have hr0Le : sigma - mu 0 ≤ mu 4 - mu 0 := by linarith [hsigma.2]
  have hr2Le : sigma - mu 2 ≤ mu 4 - mu 2 := by linarith [hsigma.2]
  have hr5Le : mu 5 - sigma ≤ mu 5 - mu 3 := by linarith [hsigma.1]
  let d := sixNodeUpperRootGapWeight mu sigma
  let R := (mu 4 - mu 0) * (mu 4 - mu 2) * (mu 5 - mu 3)
  let numerator :=
    (sigma - mu 0) * (sigma - mu 2) * (sigma - mu 3) *
      (mu 4 - sigma) * (mu 5 - sigma)
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (mul_nonneg hR0 hR2) hR5
  have hnum : 0 ≤ numerator := by
    dsimp only [numerator]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg h0 h2) (sub_nonneg.mpr hsigma.1))
          (sub_nonneg.mpr hsigma.2)) hr5
  have hresidual :
      (sigma - mu 0) * (sigma - mu 2) * (mu 5 - sigma) ≤ R := by
    dsimp only [R]
    gcongr
  have hnumLe : numerator ≤ d * R := by
    dsimp only [numerator, d, sixNodeUpperRootGapWeight]
    calc
      (sigma - mu 0) * (sigma - mu 2) * (sigma - mu 3) *
            (mu 4 - sigma) * (mu 5 - sigma) =
          ((sigma - mu 3) * (mu 4 - sigma)) *
            ((sigma - mu 0) * (sigma - mu 2) * (mu 5 - sigma)) := by ring
      _ ≤ ((sigma - mu 3) * (mu 4 - sigma)) * R := by
        exact mul_le_mul_of_nonneg_left hresidual hd
  rw [abs_div, abs_neg, heval, abs_of_pos hsepPos]
  simp only [abs_mul, abs_of_nonneg h0, abs_of_nonneg h2,
    abs_of_nonneg h3, abs_of_nonpos h4, abs_of_nonpos h5]
  have habsNumerator :
      (sigma - mu 0) * (sigma - mu 2) * (sigma - mu 3) *
          -(sigma - mu 4) * -(sigma - mu 5) = numerator := by
    dsimp only [numerator]
    ring
  rw [habsNumerator]
  calc
    numerator / (sigma - rho) ≤ numerator / (mu 3 - mu 2) :=
      div_le_div_of_nonneg_left hnum hgap hsep
    _ ≤ (d * R) / (mu 3 - mu 2) := by
      exact div_le_div_of_nonneg_right hnumLe hgap.le
    _ = (R / (mu 3 - mu 2)) * d := by ring

/-! ## Scalar absorption for the exact normalized-square law -/

/-- The exact normalized square has the remainder size
once the energy and coefficient variations have their weighted bounds. This lemma is shared verbatim by the two exceptional
faces; reflection only changes the choices of `A`, `B`, `d`, `a`, and `q`.

The explicit coefficient is immaterial downstream, but making
it explicit ensures that no compactness or hidden weighted-order assertion is
used in the absorption. -/
theorem abs_exceptional_normalizedSquare_sub_linear_le_weightedTail
    {v H₀ H₁ Cstar A B a q d E hmin D KH KA KB KC : ℝ}
    (hv : 0 ≤ v) (hvOne : v ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hqOne : |q| ≤ 1)
    (hhmin : 0 < hmin) (hH₀ : hmin ≤ H₀) (hH₁ : hmin ≤ H₁)
    (hCstar : 0 < Cstar)
    (hKH : 0 ≤ KH) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKC : 0 ≤ KC)
    (henergy : v * |H₁ - H₀| ≤
      KH * (d * a ^ 2 + v * q ^ 2 + E))
    (hA : |A| ≤ KA * d) (hB : |B| ≤ KB)
    (hscale : |H₀ - Cstar| ≤
      KC * (d * |a| + v * |q| + E)) :
    |v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁) - v -
        v * (-2 * B / Cstar) * q| ≤
      (KH / hmin + 2 * KA / hmin +
          (2 * KB * KC) / (hmin * Cstar) +
          (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) *
        (v * d * |a| + (d * a ^ 2 + v * q ^ 2 + E)) := by
  let T := d * a ^ 2 + v * q ^ 2 + E
  let S := v * d * |a| + T
  have hH₀pos : 0 < H₀ := hhmin.trans_le hH₀
  have hH₁pos : 0 < H₁ := hhmin.trans_le hH₁
  have hT : 0 ≤ T := by
    dsimp only [T]
    positivity
  have hvda : 0 ≤ v * d * |a| := by positivity
  have hphase :
      |v * (H₁ - H₀) / H₀| ≤ (KH / hmin) * T := by
    rw [abs_div, abs_mul, abs_of_nonneg hv, abs_of_pos hH₀pos]
    have hnum : v * |H₁ - H₀| ≤ KH * T := by
      simpa only [T] using henergy
    calc
      v * |H₁ - H₀| / H₀ ≤ (KH * T) / H₀ :=
        div_le_div_of_nonneg_right hnum hH₀pos.le
      _ ≤ (KH * T) / hmin :=
        div_le_div_of_nonneg_left (mul_nonneg hKH hT) hhmin hH₀
      _ = (KH / hmin) * T := by ring
  have hpivot :
      |2 * v * A * a / H₀| ≤
        (2 * KA / hmin) * (v * d * |a|) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 2), abs_of_nonneg hv, abs_of_pos hH₀pos]
    have hnum : 2 * v * |A| * |a| ≤ 2 * KA * (v * d * |a|) := by
      calc
        2 * v * |A| * |a| ≤ 2 * v * (KA * d) * |a| := by
          gcongr
        _ = 2 * KA * (v * d * |a|) := by ring
    calc
      2 * v * |A| * |a| / H₀ ≤
          (2 * KA * (v * d * |a|)) / H₀ :=
        div_le_div_of_nonneg_right hnum hH₀pos.le
      _ ≤ (2 * KA * (v * d * |a|)) / hmin := by
        apply div_le_div_of_nonneg_left _ hhmin hH₀
        positivity
      _ = (2 * KA / hmin) * (v * d * |a|) := by ring
  have hweightedScale :
      v * |q| * (d * |a| + v * |q| + E) ≤ S := by
    have hvq : 0 ≤ v * |q| := by positivity
    have hvqOne : v * |q| ≤ 1 := by
      nlinarith [abs_nonneg q]
    have hfirst : v * |q| * (d * |a|) ≤ v * d * |a| := by
      calc
        v * |q| * (d * |a|) = |q| * (v * d * |a|) := by ring
        _ ≤ 1 * (v * d * |a|) := by gcongr
        _ = v * d * |a| := one_mul _
    have hsecond : v * |q| * (v * |q|) ≤ v * q ^ 2 := by
      rw [show v * |q| * (v * |q|) = v ^ 2 * |q| ^ 2 by ring,
        sq_abs]
      calc
        v ^ 2 * q ^ 2 = v * (v * q ^ 2) := by ring
        _ ≤ 1 * (v * q ^ 2) := by
          exact mul_le_mul_of_nonneg_right hvOne
            (mul_nonneg hv (sq_nonneg q))
        _ = v * q ^ 2 := one_mul _
    have hthird : v * |q| * E ≤ E := by
      calc
        v * |q| * E ≤ 1 * E := mul_le_mul_of_nonneg_right hvqOne hE
        _ = E := one_mul E
    dsimp only [S, T]
    calc
      v * |q| * (d * |a| + v * |q| + E) =
          v * |q| * (d * |a|) +
            v * |q| * (v * |q|) + v * |q| * E := by ring
      _ ≤ v * d * |a| + v * q ^ 2 + E := by gcongr
      _ ≤ v * d * |a| + (d * a ^ 2 + v * q ^ 2 + E) := by
        nlinarith [mul_nonneg hd (sq_nonneg a)]
  have hreplace :
      |2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar)| ≤
        ((2 * KB * KC) / (hmin * Cstar)) * S := by
    have hdenPos : 0 < H₀ * Cstar := mul_pos hH₀pos hCstar
    have hdenMin : hmin * Cstar ≤ H₀ * Cstar :=
      mul_le_mul_of_nonneg_right hH₀ hCstar.le
    simp only [abs_div, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hv,
      abs_of_pos hH₀pos, abs_of_pos hCstar]
    have hnum :
        2 * v * |B| * |q| * |H₀ - Cstar| ≤
          2 * KB * KC * S := by
      calc
        2 * v * |B| * |q| * |H₀ - Cstar| ≤
            2 * v * KB * |q| *
              (KC * (d * |a| + v * |q| + E)) := by gcongr
        _ = 2 * KB * KC *
            (v * |q| * (d * |a| + v * |q| + E)) := by ring
        _ ≤ 2 * KB * KC * S := by
          gcongr
    calc
      2 * v * |B| * |q| * |H₀ - Cstar| / (H₀ * Cstar) ≤
          (2 * KB * KC * S) / (H₀ * Cstar) :=
        div_le_div_of_nonneg_right hnum hdenPos.le
      _ ≤ (2 * KB * KC * S) / (hmin * Cstar) := by
        apply div_le_div_of_nonneg_left _ (mul_pos hhmin hCstar) hdenMin
        positivity
      _ = ((2 * KB * KC) / (hmin * Cstar)) * S := by ring
  have hquadraticCore :
      v * |A * a - B * q| ^ 2 ≤
        2 * (KA ^ 2 * D + KB ^ 2) * T := by
    have hdiffSq : |A * a - B * q| ^ 2 ≤
        2 * ((|A| * |a|) ^ 2 + (|B| * |q|) ^ 2) := by
      have habsDiff : |A * a - B * q| ≤ |A * a| + |B * q| :=
        by simpa using abs_sub_le (A * a) 0 (B * q)
      rw [abs_mul A a, abs_mul B q] at habsDiff
      let x := |A| * |a|
      let y := |B| * |q|
      have hxy : |A * a - B * q| ^ 2 ≤ (x + y) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (add_nonneg (by positivity) (by positivity))).2
          (by simpa only [x, y] using habsDiff)
      have hsum : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg (x - y)]
      exact hxy.trans hsum
    have hAterm :
        v * (|A| * |a|) ^ 2 ≤ KA ^ 2 * D * (d * a ^ 2) := by
      have hAsq : |A| ^ 2 ≤ (KA * d) ^ 2 := by
        exact (sq_le_sq₀ (abs_nonneg A) (mul_nonneg hKA hd)).2 hA
      calc
        v * (|A| * |a|) ^ 2 = v * |A| ^ 2 * a ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
          ring
        _ ≤ v * (KA * d) ^ 2 * a ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAsq hv) (sq_nonneg a)
        _ = v * (KA ^ 2 * d ^ 2 * a ^ 2) := by ring
        _ ≤ 1 * (KA ^ 2 * d ^ 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_right hvOne (by positivity)
        _ = KA ^ 2 * d * (d * a ^ 2) := by ring
        _ ≤ KA ^ 2 * D * (d * a ^ 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdD (sq_nonneg KA))
            (mul_nonneg hd (sq_nonneg a))
    have hBterm :
        v * (|B| * |q|) ^ 2 ≤ KB ^ 2 * (v * q ^ 2) := by
      have hBsq : |B| ^ 2 ≤ KB ^ 2 := by
        exact (sq_le_sq₀ (abs_nonneg B) hKB).2 hB
      calc
        v * (|B| * |q|) ^ 2 = |B| ^ 2 * (v * q ^ 2) := by
          rw [mul_pow, sq_abs, sq_abs]
          ring
        _ ≤ KB ^ 2 * (v * q ^ 2) :=
          mul_le_mul_of_nonneg_right hBsq
            (mul_nonneg hv (sq_nonneg q))
    calc
      v * |A * a - B * q| ^ 2 ≤
          v * (2 * ((|A| * |a|) ^ 2 + (|B| * |q|) ^ 2)) := by
        gcongr
      _ = 2 * (v * (|A| * |a|) ^ 2 +
          v * (|B| * |q|) ^ 2) := by ring
      _ ≤ 2 * (KA ^ 2 * D * (d * a ^ 2) +
          KB ^ 2 * (v * q ^ 2)) := by gcongr
      _ ≤ 2 * (KA ^ 2 * D + KB ^ 2) * T := by
        have hKD : 0 ≤ KA ^ 2 * D := by positivity
        have hKBsq : 0 ≤ KB ^ 2 := sq_nonneg KB
        have hda : 0 ≤ d * a ^ 2 := mul_nonneg hd (sq_nonneg a)
        have hvq : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg q)
        have hcoeffX : KA ^ 2 * D ≤ KA ^ 2 * D + KB ^ 2 :=
          le_add_of_nonneg_right hKBsq
        have hcoeffY : KB ^ 2 ≤ KA ^ 2 * D + KB ^ 2 :=
          le_add_of_nonneg_left hKD
        have hcomponents :
            KA ^ 2 * D * (d * a ^ 2) + KB ^ 2 * (v * q ^ 2) ≤
              (KA ^ 2 * D + KB ^ 2) * (d * a ^ 2) +
                (KA ^ 2 * D + KB ^ 2) * (v * q ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hcoeffX hda)
            (mul_le_mul_of_nonneg_right hcoeffY hvq)
        calc
          2 * (KA ^ 2 * D * (d * a ^ 2) + KB ^ 2 * (v * q ^ 2)) ≤
              2 * ((KA ^ 2 * D + KB ^ 2) * (d * a ^ 2) +
                (KA ^ 2 * D + KB ^ 2) * (v * q ^ 2)) := by
            exact mul_le_mul_of_nonneg_left hcomponents (by norm_num)
          _ = 2 * (KA ^ 2 * D + KB ^ 2) *
              (d * a ^ 2 + v * q ^ 2) := by ring
          _ ≤ 2 * (KA ^ 2 * D + KB ^ 2) *
              (d * a ^ 2 + v * q ^ 2 + E) := by
            exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right hE)
              (mul_nonneg (by norm_num) (add_nonneg hKD hKBsq))
          _ = 2 * (KA ^ 2 * D + KB ^ 2) * T := by rfl
  have hquadratic :
      |v * (A * a - B * q) ^ 2 / (H₀ * H₁)| ≤
        ((2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) * T := by
    have hdenPos : 0 < H₀ * H₁ := mul_pos hH₀pos hH₁pos
    have hdenMin : hmin ^ 2 ≤ H₀ * H₁ := by
      rw [pow_two]
      exact mul_le_mul hH₀ hH₁ hhmin.le hH₀pos.le
    simp only [abs_div, abs_mul, abs_of_nonneg hv, abs_pow,
      abs_of_pos hH₀pos, abs_of_pos hH₁pos]
    calc
      v * |A * a - B * q| ^ 2 / (H₀ * H₁) ≤
          (2 * (KA ^ 2 * D + KB ^ 2) * T) / (H₀ * H₁) :=
        div_le_div_of_nonneg_right hquadraticCore hdenPos.le
      _ ≤ (2 * (KA ^ 2 * D + KB ^ 2) * T) / hmin ^ 2 := by
        apply div_le_div_of_nonneg_left _ (sq_pos_of_pos hhmin) hdenMin
        positivity
      _ = ((2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) * T := by ring
  have hid :
      v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁) - v -
          v * (-2 * B / Cstar) * q =
        v * (H₁ - H₀) / H₀ +
          2 * v * A * a / H₀ +
          2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar) +
          v * (A * a - B * q) ^ 2 / (H₀ * H₁) := by
    field_simp [hH₀pos.ne', hH₁pos.ne', hCstar.ne']
    ring
  have hraw :
      |v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁) - v -
          v * (-2 * B / Cstar) * q| ≤
        |v * (H₁ - H₀) / H₀| +
          |2 * v * A * a / H₀| +
          |2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar)| +
          |v * (A * a - B * q) ^ 2 / (H₀ * H₁)| := by
    rw [hid]
    let x₁ := v * (H₁ - H₀) / H₀
    let x₂ := 2 * v * A * a / H₀
    let x₃ := 2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar)
    let x₄ := v * (A * a - B * q) ^ 2 / (H₀ * H₁)
    change |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄|
    calc
      |x₁ + x₂ + x₃ + x₄| ≤ |x₁ + x₂ + x₃| + |x₄| :=
        abs_add_le _ _
      _ ≤ (|x₁ + x₂| + |x₃|) + |x₄| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ ((|x₁| + |x₂|) + |x₃|) + |x₄| := by
        gcongr
        exact abs_add_le _ _
  apply hraw.trans
  calc
    |v * (H₁ - H₀) / H₀| + |2 * v * A * a / H₀| +
          |2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar)| +
          |v * (A * a - B * q) ^ 2 / (H₀ * H₁)| ≤
        (KH / hmin) * T +
          (2 * KA / hmin) * (v * d * |a|) +
          ((2 * KB * KC) / (hmin * Cstar)) *
            (v * d * |a| + T) +
          ((2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) * T := by
      gcongr
    _ ≤ (KH / hmin + 2 * KA / hmin +
          (2 * KB * KC) / (hmin * Cstar) +
          (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) *
        (v * d * |a| + T) := by
      have hC1 : 0 ≤ KH / hmin := div_nonneg hKH hhmin.le
      have hC2 : 0 ≤ 2 * KA / hmin := by positivity
      have hC3 : 0 ≤ (2 * KB * KC) / (hmin * Cstar) := by positivity
      have hC4 : 0 ≤
          (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2 := by positivity
      have hTle : T ≤ v * d * |a| + T :=
        le_add_of_nonneg_left hvda
      have hvdaLe : v * d * |a| ≤ v * d * |a| + T :=
        le_add_of_nonneg_right hT
      have h1 := mul_le_mul_of_nonneg_left hTle hC1
      have h2 := mul_le_mul_of_nonneg_left hvdaLe hC2
      have h4 := mul_le_mul_of_nonneg_left hTle hC4
      calc
        (KH / hmin) * T +
              (2 * KA / hmin) * (v * d * |a|) +
              ((2 * KB * KC) / (hmin * Cstar)) *
                (v * d * |a| + T) +
              ((2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) * T ≤
            (KH / hmin) * (v * d * |a| + T) +
              (2 * KA / hmin) * (v * d * |a| + T) +
              ((2 * KB * KC) / (hmin * Cstar)) *
                (v * d * |a| + T) +
              ((2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) *
                (v * d * |a| + T) := by
            exact add_le_add (add_le_add (add_le_add h1 h2) le_rfl) h4
        _ = (KH / hmin + 2 * KA / hmin +
              (2 * KB * KC) / (hmin * Cstar) +
              (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) *
            (v * d * |a| + T) := by ring

/-- If the linear coefficient is normalized by the current incoming phase
energy, the radial replacement term in the preceding expansion disappears
identically. This is the exact scalar form used by the dynamic-energy
version of the dynamic coefficient. -/
theorem abs_exceptional_normalizedSquare_sub_dynamic_linear_le_weightedTail
    {v H₀ H₁ A B a q d E hmin D KH KA KB : ℝ}
    (hv : 0 ≤ v) (hvOne : v ≤ 1)
    (hd : 0 ≤ d) (hdD : d ≤ D) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hqOne : |q| ≤ 1)
    (hhmin : 0 < hmin) (hH₀ : hmin ≤ H₀) (hH₁ : hmin ≤ H₁)
    (hKH : 0 ≤ KH) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (henergy : v * |H₁ - H₀| ≤
      KH * (d * a ^ 2 + v * q ^ 2 + E))
    (hA : |A| ≤ KA * d) (hB : |B| ≤ KB) :
    |v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁) - v -
        v * (-2 * B / H₀) * q| ≤
      (KH / hmin + 2 * KA / hmin +
          (2 * (KA ^ 2 * D + KB ^ 2)) / hmin ^ 2) *
        (v * d * |a| + (d * a ^ 2 + v * q ^ 2 + E)) := by
  have hH₀pos : 0 < H₀ := hhmin.trans_le hH₀
  have h := abs_exceptional_normalizedSquare_sub_linear_le_weightedTail
    (v := v) (H₀ := H₀) (H₁ := H₁) (Cstar := H₀)
    (A := A) (B := B) (a := a) (q := q) (d := d) (E := E)
    (hmin := hmin) (D := D) (KH := KH) (KA := KA) (KB := KB)
    (KC := 0) hv hvOne hd hdD hD hE hqOne hhmin hH₀ hH₁
      hH₀pos hKH hKA hKB (by positivity) henergy hA hB (by simp)
  convert h using 1 <;> ring

/-- Transfer a weighted remainder bound from the zero-external normalized
square update to the actual omitted-mass update.  The external contribution
is absorbed into the same source term `S`; this is the abstract triangle
inequality used for both exceptional faces. -/
theorem abs_vNext_sub_linear_le_of_zeroExternal
    {vNext zeroExternal v ell q S E Cout Cnorm : ℝ}
    (hES : E ≤ S)
    (hCout : 0 ≤ Cout)
    (hexternal : |vNext - zeroExternal| ≤ Cout * E)
    (hnormal : |zeroExternal - v - v * ell * q| ≤ Cnorm * S) :
    |vNext - v - v * ell * q| ≤ (Cout + Cnorm) * S := by
  have hsplit :
      vNext - v - v * ell * q =
        (vNext - zeroExternal) +
          (zeroExternal - v - v * ell * q) := by
    ring
  rw [hsplit]
  calc
    |(vNext - zeroExternal) +
        (zeroExternal - v - v * ell * q)| ≤
        |vNext - zeroExternal| +
          |zeroExternal - v - v * ell * q| := abs_add_le _ _
    _ ≤ Cout * E + Cnorm * S := add_le_add hexternal hnormal
    _ ≤ Cout * S + Cnorm * S := by
      gcongr
    _ = (Cout + Cnorm) * S := by ring

/-! ## Product-level reduction

The estimate uses the remainder without its accompanying
transverse factor `|q|`. Keeping that product intact is important at the
endpoint strata: it avoids asking for a standalone weighted estimate which
is stronger than the displayed bracket. -/

/-- Fixed-coefficient product estimate when the normalized
mass remainder has already been bounded after multiplication by `|q|`.
The other two terms are the transverse and mass increments. -/
theorem exceptional_adaptedQuotient_fixed_product_le_of_direct_remainder_product
    {v T S F vRemainder q dq dv Cvr Cq Cv : ℝ}
    (hv : 0 ≤ v) (hCq : 0 ≤ Cq) (hCv : 0 ≤ Cv)
    (hvRemainderProduct : |vRemainder| * |q| ≤ Cvr * F)
    (hdq : |dq| ≤ Cq * T)
    (hdv : |dv| ≤ Cv * S)
    (hvT : v * T ≤ F)
    (hchartT : S * T ≤ F) :
    |vRemainder| * |q| + |v| * |dq| + |dv| * |dq| ≤
      (Cvr + Cq + Cv * Cq) * F := by
  have hdvNonnegative : 0 ≤ Cv * S :=
    le_trans (abs_nonneg dv) hdv
  have hvdq : |v| * |dq| ≤ Cq * F := by
    rw [abs_of_nonneg hv]
    calc
      v * |dq| ≤ v * (Cq * T) :=
        mul_le_mul_of_nonneg_left hdq hv
      _ = Cq * (v * T) := by ring
      _ ≤ Cq * F := mul_le_mul_of_nonneg_left hvT hCq
  have hdvdq : |dv| * |dq| ≤ Cv * Cq * F := by
    calc
      |dv| * |dq| ≤ (Cv * S) * (Cq * T) :=
        mul_le_mul hdv hdq (abs_nonneg dq) hdvNonnegative
      _ = (Cv * Cq) * (S * T) := by ring
      _ ≤ (Cv * Cq) * F :=
        mul_le_mul_of_nonneg_left hchartT (mul_nonneg hCv hCq)
  calc
    |vRemainder| * |q| + |v| * |dq| + |dv| * |dq| ≤
        Cvr * F + Cq * F + Cv * Cq * F := by
      exact add_le_add (add_le_add hvRemainderProduct hvdq) hdvdq
    _ = (Cvr + Cq + Cv * Cq) * F := by ring

end

end ProofProject
