module

public import ProofProject.TwoStepCoefficientTail

@[expose] public section


/-!
# The four-node Lagrange cocycle for neutral external modes
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fourNodeLagrangeCoeff (lam : ι → ℝ) (S : Finset ι) (t : ℝ) (i : ι) : ℝ :=
  (Lagrange.basis S lam i).eval t

theorem sum_fourNodeLagrangeCoeff
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) (t : ℝ) :
    ∑ i ∈ S, fourNodeLagrangeCoeff lam S t i = 1 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  calc
    ∑ i ∈ S, fourNodeLagrangeCoeff lam S t i =
        (Lagrange.interpolate S lam (1 : ι → ℝ)).eval t := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [fourNodeLagrangeCoeff]
    _ = 1 := by rw [Lagrange.interpolate_one hlam hSne]; simp

theorem fourNode_lagrange_eval
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) {f : Polynomial ℝ}
    (hf : f.degree < (4 : WithBot ℕ)) (t : ℝ) :
    f.eval t = ∑ i ∈ S, fourNodeLagrangeCoeff lam S t i * f.eval (lam i) := by
  have hfS : f.degree < (S.card : WithBot ℕ) := by simpa [hS] using hf
  have heq := Lagrange.eq_interpolate (s := S) (v := lam) hlam hfS
  calc
    f.eval t = (Lagrange.interpolate S lam (fun i ↦ f.eval (lam i))).eval t := by
      rw [← heq]
    _ = ∑ i ∈ S, fourNodeLagrangeCoeff lam S t i * f.eval (lam i) := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [fourNodeLagrangeCoeff, mul_comm]

theorem abs_log_one_sub_add_le_two_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have hxlt : |x| < 1 := by linarith
  have h := Real.abs_log_sub_add_sum_range_le hxlt 1
  have hden : 1 / 2 ≤ 1 - |x| := by linarith
  have hdenpos : 0 < 1 - |x| := lt_of_lt_of_le (by norm_num) hden
  have hquot : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ hdenpos]
    nlinarith [sq_nonneg x, sq_abs x]
  have h' : |Real.log (1 - x) + x| ≤ |x| ^ 2 / (1 - |x|) := by
    simpa [Finset.sum_range_succ, add_comm] using h
  exact h'.trans hquot

theorem abs_log_one_add_sub_le_two_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := abs_log_one_sub_add_le_two_sq (x := -x) (by simpa using hx)
  simpa [sub_eq_add_neg] using h

theorem fourNode_neutral_log_remainder_bound
    {S : Finset ι} {Lambda eps : ι → ℝ}
    {epsExternal h He Ho C : ℝ}
    (hh : 0 < h) (hC : 0 ≤ C)
    (hHe : 0 < He) (hHeHo : He ≤ Ho)
    (hHoLower : h / 2 ≤ Ho) (hHoUpper : Ho ≤ h)
    (hinterp : epsExternal = ∑ i ∈ S, Lambda i * eps i)
    (hext : |epsExternal| ≤ C * (h - He))
    (hcore : ∀ i ∈ S, |eps i| ≤ C * (h - He))
    (hsmall : C * (h - He) ≤ h / 4) :
    |Real.log (1 - epsExternal / (2 * h - Ho)) +
        ∑ i ∈ S, Lambda i * Real.log (1 + eps i / Ho)| ≤
      ((4 * C + 2 * C ^ 2 +
          8 * C ^ 2 * (∑ i ∈ S, |Lambda i|)) / h ^ 2) *
        (h - He) ^ 2 := by
  let d := h - He
  let A := 2 * h - Ho
  let L := ∑ i ∈ S, |Lambda i|
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hA : h ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := hh.trans_le hA
  have hHopos : 0 < Ho := lt_of_lt_of_le (half_pos hh) hHoLower
  have hAB : 0 ≤ A - Ho := by dsimp [A]; linarith
  have hABle : A - Ho ≤ 2 * d := by dsimp [A, d]; linarith
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hxhalf : |epsExternal / A| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hApos, div_le_iff₀ hApos]
    calc
      |epsExternal| ≤ C * d := by simpa [d] using hext
      _ ≤ h / 4 := by simpa [d] using hsmall
      _ ≤ (1 / 2) * A := by nlinarith
  have hyhalf (i : ι) (hi : i ∈ S) : |eps i / Ho| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hHopos, div_le_iff₀ hHopos]
    calc
      |eps i| ≤ C * d := by simpa [d] using hcore i hi
      _ ≤ h / 4 := by simpa [d] using hsmall
      _ ≤ (1 / 2) * Ho := by nlinarith
  have hxC : |epsExternal / A| ≤ C * d / h := by
    rw [abs_div, abs_of_pos hApos]
    calc
      |epsExternal| / A ≤ (C * d) / A :=
        div_le_div_of_nonneg_right (by simpa [d] using hext) hApos.le
      _ ≤ (C * d) / h := by
        exact div_le_div_of_nonneg_left (mul_nonneg hC hd) hh hA
  have hyC (i : ι) (hi : i ∈ S) : |eps i / Ho| ≤ 2 * C * d / h := by
    rw [abs_div, abs_of_pos hHopos]
    have hnum : |eps i| ≤ C * d := by simpa [d] using hcore i hi
    rw [div_le_iff₀ hHopos]
    have hh2 : h ≤ 2 * Ho := by linarith
    have hright : C * d ≤ (2 * C * d / h) * Ho := by
      rw [div_mul_eq_mul_div]
      rw [le_div_iff₀ hh]
      nlinarith [mul_nonneg (mul_nonneg hC hd) (sub_nonneg.mpr hh2)]
    exact hnum.trans hright
  have hlinearEq :
      -epsExternal / A + ∑ i ∈ S, Lambda i * (eps i / Ho) =
        epsExternal * (A - Ho) / (A * Ho) := by
    have hsum : ∑ i ∈ S, Lambda i * (eps i / Ho) = epsExternal / Ho := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, ← hinterp]
    rw [hsum]
    field_simp [hApos.ne', hHopos.ne']
    ring
  have hdenLower : h * (h / 2) ≤ A * Ho :=
    mul_le_mul hA hHoLower (by positivity) hApos.le
  have hlinear :
      |-epsExternal / A + ∑ i ∈ S, Lambda i * (eps i / Ho)| ≤
        (4 * C / h ^ 2) * d ^ 2 := by
    rw [hlinearEq, abs_div, abs_mul, abs_of_pos (mul_pos hApos hHopos),
      abs_of_nonneg hAB]
    have hnum : |epsExternal| * (A - Ho) ≤ (C * d) * (2 * d) :=
      mul_le_mul (by simpa [d] using hext) hABle hAB (mul_nonneg hC hd)
    calc
      |epsExternal| * (A - Ho) / (A * Ho) ≤
          ((C * d) * (2 * d)) / (A * Ho) :=
        div_le_div_of_nonneg_right hnum (mul_pos hApos hHopos).le
      _ ≤ ((C * d) * (2 * d)) / (h * (h / 2)) := by
        exact div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hC hd) (mul_nonneg (by norm_num) hd))
          (mul_pos hh (half_pos hh)) hdenLower
      _ = (4 * C / h ^ 2) * d ^ 2 := by field_simp [hh.ne']; ring
  have hremExt :
      |Real.log (1 - epsExternal / A) + epsExternal / A| ≤
        (2 * C ^ 2 / h ^ 2) * d ^ 2 := by
    have hr := abs_log_one_sub_add_le_two_sq hxhalf
    have hsquare : (epsExternal / A) ^ 2 ≤ (C * d / h) ^ 2 := by
      rw [sq_le_sq]
      have hy : 0 ≤ C * d / h := div_nonneg (mul_nonneg hC hd) hh.le
      simpa [abs_of_nonneg hy] using hxC
    calc
      _ ≤ 2 * (epsExternal / A) ^ 2 := hr
      _ ≤ 2 * (C * d / h) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (by norm_num)
      _ = (2 * C ^ 2 / h ^ 2) * d ^ 2 := by field_simp [hh.ne']
  have hremCore (i : ι) (hi : i ∈ S) :
      |Real.log (1 + eps i / Ho) - eps i / Ho| ≤
        (8 * C ^ 2 / h ^ 2) * d ^ 2 := by
    have hr := abs_log_one_add_sub_le_two_sq (hyhalf i hi)
    have hsquare : (eps i / Ho) ^ 2 ≤ (2 * C * d / h) ^ 2 := by
      rw [sq_le_sq]
      have hy : 0 ≤ 2 * C * d / h := by positivity
      simpa [abs_of_nonneg hy] using hyC i hi
    calc
      _ ≤ 2 * (eps i / Ho) ^ 2 := hr
      _ ≤ 2 * (2 * C * d / h) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (by norm_num)
      _ = (8 * C ^ 2 / h ^ 2) * d ^ 2 := by field_simp [hh.ne']; ring
  have hweighted :
      |∑ i ∈ S, Lambda i *
          (Real.log (1 + eps i / Ho) - eps i / Ho)| ≤
        L * ((8 * C ^ 2 / h ^ 2) * d ^ 2) := by
    calc
      _ ≤ ∑ i ∈ S,
          |Lambda i * (Real.log (1 + eps i / Ho) - eps i / Ho)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, |Lambda i| * ((8 * C ^ 2 / h ^ 2) * d ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hremCore i hi) (abs_nonneg _)
      _ = L * ((8 * C ^ 2 / h ^ 2) * d ^ 2) := by
        rw [Finset.sum_mul]
  have hdecomp :
      Real.log (1 - epsExternal / A) +
          ∑ i ∈ S, Lambda i * Real.log (1 + eps i / Ho) =
        (Real.log (1 - epsExternal / A) + epsExternal / A) +
        (-epsExternal / A + ∑ i ∈ S, Lambda i * (eps i / Ho)) +
        ∑ i ∈ S, Lambda i *
          (Real.log (1 + eps i / Ho) - eps i / Ho) := by
    have hsumSplit :
        ∑ i ∈ S, Lambda i * Real.log (1 + eps i / Ho) =
          ∑ i ∈ S, Lambda i * (eps i / Ho) +
          ∑ i ∈ S, Lambda i *
            (Real.log (1 + eps i / Ho) - eps i / Ho) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hsumSplit]
    ring
  rw [hdecomp]
  calc
    _ ≤ |Real.log (1 - epsExternal / A) + epsExternal / A| +
          |-epsExternal / A + ∑ i ∈ S, Lambda i * (eps i / Ho)| +
          |∑ i ∈ S, Lambda i *
            (Real.log (1 + eps i / Ho) - eps i / Ho)| := by
      exact (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ (2 * C ^ 2 / h ^ 2) * d ^ 2 +
          (4 * C / h ^ 2) * d ^ 2 +
          L * ((8 * C ^ 2 / h ^ 2) * d ^ 2) :=
      add_le_add (add_le_add hremExt hlinear) hweighted
    _ = ((4 * C + 2 * C ^ 2 + 8 * C ^ 2 * L) / h ^ 2) * d ^ 2 := by
      field_simp [hh.ne']
      ring
  

theorem log_spectralWeight_twoBlock_increment
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (k : ℕ) (i : ι)
    (hw : 0 < spectralWeight (y k) i)
    (hq : twoBlockProduct lam (spectralWeight (y k))
      (spectralWeight (y (k + 1))) (lam i) ≠ 0) :
    Real.log (spectralWeight (y (k + 2)) i) -
        Real.log (spectralWeight (y k) i) =
      2 * Real.log
          |twoBlockProduct lam (spectralWeight (y k))
            (spectralWeight (y (k + 1))) (lam i)| -
        Real.log (twoStepOrbitEnergy lam y k) -
        Real.log (twoStepOrbitEnergy lam y (k + 1)) := by
  let q := twoBlockProduct lam (spectralWeight (y k))
    (spectralWeight (y (k + 1))) (lam i)
  let H₀ := twoStepOrbitEnergy lam y k
  let H₁ := twoStepOrbitEnergy lam y (k + 1)
  have hH₀ : 0 < H₀ := twoStepOrbit_energy_pos hblock k
  have hH₁ : 0 < H₁ := twoStepOrbit_energy_pos hblock (k + 1)
  have hrec := twoStepOrbit_weight_twoBlock_recurrence hblock k i
  change spectralWeight (y (k + 2)) i = q ^ 2 / (H₀ * H₁) *
    spectralWeight (y k) i at hrec
  have hm : 0 < q ^ 2 / (H₀ * H₁) :=
    div_pos (sq_pos_of_ne_zero hq) (mul_pos hH₀ hH₁)
  rw [hrec, Real.log_mul hm.ne' hw.ne']
  have hden : H₀ * H₁ ≠ 0 := mul_ne_zero hH₀.ne' hH₁.ne'
  rw [Real.log_div (pow_ne_zero 2 hq) hden, Real.log_pow,
    Real.log_mul hH₀.ne' hH₁.ne', ← Real.log_abs q]
  ring

def evenQuarticResidualPolynomial (lam : ι → ℝ) (y : ℕ → ι → ℝ)
    (aE bE aO bO h : ℝ) (n : ℕ) : Polynomial ℝ :=
  twoMonicPolynomial lam (spectralWeight (y (2 * n))) *
      twoMonicPolynomial lam (spectralWeight (y (2 * n + 1))) -
    (twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO -
      Polynomial.C h + Polynomial.C (twoStepOrbitEnergy lam y (2 * n + 1)))

@[simp]
theorem evenQuarticResidualPolynomial_eval
    (lam : ι → ℝ) (y : ℕ → ι → ℝ)
    (aE bE aO bO h t : ℝ) (n : ℕ) :
    (evenQuarticResidualPolynomial lam y aE bE aO bO h n).eval t =
      twoBlockProduct lam (spectralWeight (y (2 * n)))
          (spectralWeight (y (2 * n + 1))) t -
        (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t - h +
          twoStepOrbitEnergy lam y (2 * n + 1)) := by
  simp [evenQuarticResidualPolynomial, twoBlockProduct]

theorem evenQuarticResidualPolynomial_degree_lt
    (lam : ι → ℝ) (y : ℕ → ι → ℝ)
    (aE bE aO bO h : ℝ) (n : ℕ) :
    (evenQuarticResidualPolynomial lam y aE bE aO bO h n).degree <
      (4 : WithBot ℕ) := by
  let P := twoMonicPolynomial lam (spectralWeight (y (2 * n))) *
    twoMonicPolynomial lam (spectralWeight (y (2 * n + 1)))
  let Q := twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO
  have hP : Polynomial.IsMonicOfDegree P 4 := by
    dsimp [P]
    simpa using
      (twoMonicPolynomial_isMonicOfDegree lam (spectralWeight (y (2 * n)))).mul
        (twoMonicPolynomial_isMonicOfDegree lam (spectralWeight (y (2 * n + 1))))
  have hQ : Polynomial.IsMonicOfDegree Q 4 := by
    dsimp [Q]
    simpa using (twoStepLimitPolynomial_isMonicOfDegree aE bE).mul
      (twoStepLimitPolynomial_isMonicOfDegree aO bO)
  have hPQ : (P - Q).natDegree < 4 := hP.natDegree_sub_lt (by omega) hQ
  have hC :
      (Polynomial.C (h - twoStepOrbitEnergy lam y (2 * n + 1))).natDegree < 4 := by
    rw [Polynomial.natDegree_C]
    omega
  have hnat :
      (evenQuarticResidualPolynomial lam y aE bE aO bO h n).natDegree < 4 := by
    have hid : evenQuarticResidualPolynomial lam y aE bE aO bO h n =
        (P - Q) + Polynomial.C (h - twoStepOrbitEnergy lam y (2 * n + 1)) := by
      dsimp [evenQuarticResidualPolynomial, P, Q]
      rw [map_sub]
      ring
    rw [hid]
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hPQ hC)
  by_cases hz : evenQuarticResidualPolynomial lam y aE bE aO bO h n = 0
  · rw [hz, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe 4
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mp hnat

theorem evenQuarticResidual_lagrange
    {lam : ι → ℝ} {S : Finset ι} (hlam : Set.InjOn lam S)
    (hS : S.card = 4) (y : ℕ → ι → ℝ)
    (aE bE aO bO h t : ℝ) (n : ℕ) :
    (evenQuarticResidualPolynomial lam y aE bE aO bO h n).eval t =
      ∑ i ∈ S, fourNodeLagrangeCoeff lam S t i *
        (evenQuarticResidualPolynomial lam y aE bE aO bO h n).eval (lam i) := by
  exact fourNode_lagrange_eval hlam hS
    (evenQuarticResidualPolynomial_degree_lt lam y aE bE aO bO h n) t

end

end ProofProject
