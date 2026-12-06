module

public import RestartedCG.QuarticExampleNormalizedTimeJetStatement
public import RestartedCG.QuarticExampleConjugatedReturn
public import RestartedCG.QuarticExampleLocalComposition
public import RestartedCG.QuarticExampleLocalDerivativeCalculus

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

private def TimeScalarJet (f : PrescribedWeightTimePoint → ℝ) (x : PrescribedWeightTimePoint)
    (B : ℝ) : Prop := ContDiffAt ℝ 5 f x ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f x‖ ≤ B

private theorem TimeScalarJet.linear (L : PrescribedWeightTimePoint →L[ℝ] ℝ)
    (x : PrescribedWeightTimePoint) (B : ℝ) (hB : 1 ≤ B) (hL : ‖L‖ ≤ 1)
    (hx : ‖L x‖ ≤ B) : TimeScalarJet L x B := by
  refine ⟨L.contDiff.contDiffAt, ?_⟩
  intro k hk
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ j =>
    apply (prescribedLinearPositiveOrderJet L x (j + 1) (by omega)).trans
    apply le_trans _ hB
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg L) hL (j + 1)

private theorem TimeScalarJet.mul {f g : PrescribedWeightTimePoint → ℝ}
    {x : PrescribedWeightTimePoint} {A B : ℝ} (hf : TimeScalarJet f x A)
    (hg : TimeScalarJet g x B) (hA : 0 ≤ A) (hB : 0 ≤ B) : TimeScalarJet (f * g) x (32 * A * B) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro k hk
  have hfB (j : ℕ) (hj : j ≤ 5) : ‖iteratedFDeriv ℝ j f x‖ ≤ A * (1 : ℝ) ^ j := by
    simpa only [one_pow, mul_one] using hf.2 j hj
  have hgB (j : ℕ) (hj : j ≤ 5) : ‖iteratedFDeriv ℝ j g x‖ ≤ B * (1 : ℝ) ^ j := by
    simpa only [one_pow, mul_one] using hg.2 j hj
  apply (prescribedLocalWeightedDerivativeProduct _ f g x 5 A B 1 1 hf.1 hg.1 hA hB
    zero_le_one zero_le_one hfB hgB k hk).trans
  have h : ((1 : ℝ) + 1) ^ k ≤ 32 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
  calc
    _ ≤ A * B * 32 := mul_le_mul_of_nonneg_left h (mul_nonneg hA hB)
    _ = _ := by ring

private theorem TimeScalarJet.mono {f : PrescribedWeightTimePoint → ℝ}
    {x : PrescribedWeightTimePoint} {A B : ℝ} (hf : TimeScalarJet f x A) (h : A ≤ B) :
    TimeScalarJet f x B := ⟨hf.1, fun k hk ↦ (hf.2 k hk).trans h⟩

private theorem timeScaleOne : 1 ≤ prescribedTimeMagnitude := by
  change (1 : ℝ) ≤ (2 : ℝ) ^ (500002 : ℤ)
  rw [← zpow_zero (2 : ℝ)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem timeScalePos : 0 < prescribedTimeMagnitude := zero_lt_one.trans_le timeScaleOne

private theorem normalizedArgumentJet (τ q : ℝ) (z : Fin 7 → ℝ)
    (hτ : |τ| ≤ 1) (hq : |q| ≤ 4) (ha : |z 0| ≤ 4) (hz : ‖z‖ ≤ prescribedTimeMagnitude) :
    ContDiffAt ℝ 5 prescribedNormalizedTimeArgument (τ, q, z) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedNormalizedTimeArgument (τ, q, z)‖ ≤
      supplementDyadic 10 := by
  let x : PrescribedWeightTimePoint := (τ, q, z)
  let f := prescribedNormalizedTimeArgument
  let T := ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 7 → ℝ))
  let S := ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 7 → ℝ))
  let P := (ContinuousLinearMap.fst ℝ ℝ (Fin 7 → ℝ)).comp S
  let V (i : Fin 7) := (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ)).comp S)
  have hT : TimeScalarJet T x 1 := TimeScalarJet.linear T x 1 le_rfl
    (ContinuousLinearMap.norm_fst_le ..) (by simpa [T, x, Real.norm_eq_abs] using hτ)
  have hPnorm : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro y
    change ‖y.2.1‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using (norm_fst_le y.2).trans (norm_snd_le y)
  have hP : TimeScalarJet P x 4 :=
    TimeScalarJet.linear P x 4 (by norm_num) hPnorm (by simpa [P, S, x, Real.norm_eq_abs] using hq)
  have hVnorm (i : Fin 7) : ‖V i‖ ≤ 1 := by
    apply (V i).opNorm_le_bound zero_le_one
    intro y
    change ‖y.2.2 i‖ ≤ 1 * ‖y‖
    simpa only [one_mul] using ((norm_le_pi_norm y.2.2 i).trans (norm_snd_le y.2)).trans (norm_snd_le y)
  have hA : TimeScalarJet (V 0) x 4 :=
    TimeScalarJet.linear (V 0) x 4 (by norm_num) (hVnorm 0)
      (by simpa [V, S, x, Real.norm_eq_abs] using ha)
  let M (i : Fin 7) := prescribedTimeMagnitude⁻¹ • V i
  let N (i : Fin 7) := (prescribedTimeMagnitude ^ 2)⁻¹ • V i
  have hM (i : Fin 7) : TimeScalarJet (M i) x 1 := by
    have hi : 0 < prescribedTimeMagnitude⁻¹ := inv_pos.mpr timeScalePos
    apply TimeScalarJet.linear (M i) x 1 le_rfl
    · dsimp only [M]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
      simpa only [mul_one] using mul_le_mul (inv_le_one_of_one_le₀ timeScaleOne) (hVnorm i)
        (norm_nonneg _) zero_le_one
    · change ‖prescribedTimeMagnitude⁻¹ * z i‖ ≤ 1
      rw [norm_mul, Real.norm_eq_abs (prescribedTimeMagnitude⁻¹), abs_of_pos hi]
      apply (mul_le_mul_of_nonneg_left ((norm_le_pi_norm z i).trans hz) hi.le).trans
      exact (inv_mul_cancel₀ timeScalePos.ne').le
  have hN (i : Fin 7) : TimeScalarJet (N i) x 1 := by
    have hBpos : 0 < prescribedTimeMagnitude ^ 2 := sq_pos_of_pos timeScalePos
    have hB₁ : 1 ≤ prescribedTimeMagnitude ^ 2 := one_le_pow₀ timeScaleOne
    have hi : 0 < (prescribedTimeMagnitude ^ 2)⁻¹ := inv_pos.mpr hBpos
    apply TimeScalarJet.linear (N i) x 1 le_rfl
    · dsimp only [N]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
      simpa only [mul_one] using mul_le_mul (inv_le_one_of_one_le₀ hB₁) (hVnorm i)
        (norm_nonneg _) zero_le_one
    · change ‖(prescribedTimeMagnitude ^ 2)⁻¹ * z i‖ ≤ 1
      rw [norm_mul, Real.norm_eq_abs ((prescribedTimeMagnitude ^ 2)⁻¹), abs_of_pos hi]
      have hB₂ : prescribedTimeMagnitude ≤ prescribedTimeMagnitude ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right timeScalePos.le timeScaleOne
      apply (mul_le_mul_of_nonneg_left (((norm_le_pi_norm z i).trans hz).trans hB₂) hi.le).trans
      exact (inv_mul_cancel₀ hBpos.ne').le
  have hCore (i : Fin 7) :
      TimeScalarJet (fun y ↦ (y.1 / prescribedTimeMagnitude) * y.2.2 i) x 32 := by
    have h := hT.mul (hM i) zero_le_one zero_le_one
    have he : (fun y : PrescribedWeightTimePoint ↦ (y.1 / prescribedTimeMagnitude) * y.2.2 i) =
        (fun y ↦ T y) * (fun y ↦ M i y) := by
      funext y
      change y.1 / prescribedTimeMagnitude * y.2.2 i = y.1 * (prescribedTimeMagnitude⁻¹ * y.2.2 i)
      rw [div_eq_mul_inv, mul_assoc]
    rw [he]
    simpa only [mul_one] using h
  have hExt (i : Fin 7) :
      TimeScalarJet (fun y ↦ (y.1 / prescribedTimeMagnitude) ^ 2 * y.2.2 i) x 1024 := by
    have hT2 : TimeScalarJet ((fun y ↦ T y) * T) x 32 := by
      simpa only [mul_one] using hT.mul hT zero_le_one zero_le_one
    have h := hT2.mul (hN i) (by norm_num) zero_le_one
    have he : (fun y : PrescribedWeightTimePoint ↦ (y.1 / prescribedTimeMagnitude) ^ 2 * y.2.2 i) =
        ((fun y ↦ T y) * (fun y ↦ T y)) * (fun y ↦ N i y) := by
      funext y
      change (y.1 / prescribedTimeMagnitude) ^ 2 * y.2.2 i =
        (y.1 * y.1) * ((prescribedTimeMagnitude ^ 2)⁻¹ * y.2.2 i)
      rw [div_pow, div_eq_mul_inv, pow_two, mul_assoc]
    rw [he]
    simpa only [mul_one, show (32 : ℝ) * 32 = 1024 by norm_num] using h
  have hCoord (i : Fin 7) : TimeScalarJet (fun y ↦ (f y).2 i) x (supplementDyadic 10) := by
    fin_cases i
    · exact hA.mono (by norm_num [supplementDyadic])
    · exact (hCore 1).mono (by norm_num [supplementDyadic])
    · exact (hCore 2).mono (by norm_num [supplementDyadic])
    · exact (hCore 3).mono (by norm_num [supplementDyadic])
    · exact (hCore 4).mono (by norm_num [supplementDyadic])
    · exact (hExt 5).mono (by norm_num [supplementDyadic])
    · exact (hExt 6).mono (by norm_num [supplementDyadic])
  have hf : ContDiffAt ℝ 5 f x := hP.1.prodMk (contDiffAt_pi.mpr fun i ↦ (hCoord i).1)
  refine ⟨hf, fun k hk ↦ ?_⟩
  apply prescribedProductJetBound f x 5 k hk _ (zpow_pos (by norm_num) _).le hf
  · exact (hP.mono (by norm_num [supplementDyadic])).2 k hk
  · exact prescribedLocalPiJetBound (fun y ↦ (f y).2) x 5 k hk _ (zpow_pos (by norm_num) _).le
      (fun i ↦ (hCoord i).1) (fun i ↦ (hCoord i).2 k hk)

set_option maxHeartbeats 1000000 in
theorem prescribedNormalizedTimeReturnJet : PrescribedNormalizedTimeReturnJet := by
  intro α c v qStar omega d hd q hq t z ha hz ht x F
  have hτ : |prescribedTimeMagnitude * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos timeScalePos]
    apply (mul_le_mul_of_nonneg_left ht timeScalePos.le).trans
    change (2 : ℝ) ^ (500002 : ℤ) * (2 : ℝ) ^ (-2000000 : ℤ) ≤ 1
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq4 : |q| ≤ 4 := by
    rw [abs_le]
    unfold restartFourQInterval at hq
    constructor <;> linarith [hq.1, hq.2]
  have hdata := (show IsRestartFourAlgebraicHopfCertificate d from hd).2.2.2.2.2.1 q hq
  have hα : α q ∈ restartFourAlphaInterval := hdata.2.2.2.1
  unfold restartFourAlphaInterval at hα
  have ha4 : |z 0| ≤ 4 := by
    have hα₁ : |α q| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
    have h := abs_add_le (z 0 - α q) (α q)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add ha hα₁).trans (by norm_num [supplementDyadic]))
  obtain ⟨hf, hfB⟩ := normalizedArgumentJet (prescribedTimeMagnitude * t) q z hτ hq4 ha4 hz
  let y := prescribedWeightScale t z
  have harg : prescribedNormalizedTimeArgument x = (q, y) := by
    change (q, prescribedWeightScale (prescribedTimeMagnitude * t / prescribedTimeMagnitude) z) = _
    rw [mul_comm prescribedTimeMagnitude, mul_div_cancel_right₀ _ timeScalePos.ne']
  have hζ : ‖(![z 1, z 2, z 3, z 4] : Fin 4 → ℝ)‖ ≤ prescribedTimeMagnitude := by
    apply (pi_norm_le_iff_of_nonneg timeScalePos.le).mpr
    intro i
    fin_cases i
    · exact (norm_le_pi_norm z 1).trans hz
    · exact (norm_le_pi_norm z 2).trans hz
    · exact (norm_le_pi_norm z 3).trans hz
    · exact (norm_le_pi_norm z 4).trans hz
  have hsmall : |t| * prescribedTimeMagnitude ≤ supplementDyadic (-1499998) := by
    apply (mul_le_mul_of_nonneg_right ht timeScalePos.le).trans
    change (2 : ℝ) ^ (-2000000 : ℤ) * (2 : ℝ) ^ (500002 : ℤ) ≤ (2 : ℝ) ^ (-1499998 : ℤ)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  have ht1 : |t| ≤ 1 := ht.trans (by
    change (2 : ℝ) ^ (-2000000 : ℤ) ≤ (1 : ℝ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hscaledCore : ‖(![y 1, y 2, y 3, y 4] : Fin 4 → ℝ)‖ ≤ supplementDyadic (-1499998) := by
    have he : ![y 1, y 2, y 3, y 4] = t • (![z 1, z 2, z 3, z 4] : Fin 4 → ℝ) := by
      funext i
      fin_cases i <;> rfl
    rw [he, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hζ (abs_nonneg _)).trans hsmall
  have hscaledExt (i : Fin 7) : |t ^ 2 * z i| ≤ supplementDyadic (-1499998) := by
    rw [abs_mul, abs_pow]
    have hpower : |t| ^ 2 ≤ |t| := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
    have hZi : |z i| ≤ prescribedTimeMagnitude := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z i).trans hz
    exact (mul_le_mul hpower hZi (abs_nonneg _) (abs_nonneg _)).trans hsmall
  have hδ : ‖(![y 1, y 2, y 3, y 4] : Fin 4 → ℝ)‖ + |y 5| + |y 6| ≤ supplementDyadic (-1000000) := by
    apply (add_le_add (add_le_add hscaledCore (hscaledExt 5)) (hscaledExt 6)).trans
    let v := supplementDyadic (-1499998)
    have hv : 0 < v := zpow_pos (by norm_num) _
    have hsum : v + v + v ≤ supplementDyadic 2 * v := by
      rw [show supplementDyadic 2 = (4 : ℝ) by norm_num [supplementDyadic]]
      linarith only [hv]
    apply hsum.trans
    dsimp only [v, supplementDyadic]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hy0 : y 0 = z 0 := rfl
  have hMay : |y 0 - α q| ≤ supplementDyadic (-24) := by simpa only [hy0] using ha
  obtain ⟨hg, hgB⟩ := prescribedConjugatedReturnSharpJet α c v qStar omega hd q hq y hMay hδ
  let g := prescribedConjugatedReturn d
  have hg' : ContDiffAt ℝ 5 g (prescribedNormalizedTimeArgument x) := by rwa [harg]
  refine ⟨hg'.comp x hf, fun k hk ↦ ?_⟩
  let D := supplementDyadic 10
  have hD : 1 ≤ D := by norm_num [D, supplementDyadic]
  have hs (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j g (prescribedNormalizedTimeArgument x)‖ ≤ supplementDyadic 900000 := by
    rw [harg]
    exact (hgB j (hj.trans hk)).le
  have hp (j : ℕ) (hj : j ≤ k) (hj₁ : 1 ≤ j) :
      ‖iteratedFDeriv ℝ j prescribedNormalizedTimeArgument x‖ ≤ D ^ j :=
    (hfB j (hj.trans hk)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hj₁)
  apply (prescribedLocalCompositionBound prescribedNormalizedTimeArgument g x 5 k hk hf hg'
    (supplementDyadic 900000) D hs hp).trans_lt
  have hfac : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (zpow_pos (by norm_num) _).le)
    (pow_nonneg (zero_le_one.trans hD) _)).trans_lt
  dsimp only [D, supplementDyadic]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

end ForsytheCG