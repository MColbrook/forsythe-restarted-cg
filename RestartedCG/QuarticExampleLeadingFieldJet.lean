module

public import RestartedCG.QuarticExampleLeadingFieldJetStatement
public import RestartedCG.QuarticExampleConjugatedReturn
public import RestartedCG.QuarticExampleCubicJets

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject

private theorem coordinateNorm (i : Fin 7) : ‖prescribedChartCoordinate i‖ ≤ 1 := by
  let L := prescribedChartCoordinate i
  apply L.opNorm_le_bound zero_le_one
  intro x
  change ‖x.2 i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using (norm_le_pi_norm x.2 i).trans (norm_snd_le x)

private theorem maskNorm (keepParameter : Bool) (keep : Fin 7 → Bool) :
    ‖prescribedChartMask keepParameter keep‖ ≤ 1 := by
  let L := prescribedChartMask keepParameter keep
  apply L.opNorm_le_bound zero_le_one
  intro y
  rw [one_mul, Prod.norm_def]
  refine max_le ?_ ?_
  · cases keepParameter
    · change ‖(0 : ℝ)‖ ≤ ‖y‖
      exact (norm_zero.trans_le (norm_nonneg _))
    · exact norm_fst_le y
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro i
    change ‖(if keep i then prescribedChartCoordinate i else 0) y‖ ≤ ‖y‖
    split
    · exact (norm_le_pi_norm y.2 i).trans (norm_snd_le y)
    · change ‖(0 : ℝ)‖ ≤ ‖y‖
      exact (norm_zero.trans_le (norm_nonneg _))

private theorem maskBase (q : ℝ) (z : Fin 7 → ℝ) :
    prescribedChartBase (q, z) = (q, prescribedRawSheet (z 0)) := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> rfl

private theorem exteriorUnitNorm (g : Fin 2) : ‖prescribedExteriorUnit g‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le (by norm_num [prescribedExteriorUnit]) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro i
  by_cases h : i = prescribedChartExterior g
  · subst i
    simp [prescribedExteriorUnit]
  · simp [prescribedExteriorUnit, Pi.single_eq_of_ne h]

private theorem dyadicMul (a b : ℤ) : supplementDyadic a * supplementDyadic b = supplementDyadic (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

private theorem dyadicLe {a b : ℤ} (h : a ≤ b) :
    supplementDyadic a ≤ supplementDyadic b := zpow_le_zpow_right₀ (by norm_num) h

private theorem dyadicPos (a : ℤ) : 0 < supplementDyadic a := zpow_pos (by norm_num) a

private theorem cubicCompMask
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : PrescribedWeightChartPoint → F) (x : PrescribedWeightChartPoint)
    (hf : CubicJetBound f (prescribedChartBase x) (supplementDyadic 1000000)) :
    CubicJetBound (f ∘ prescribedChartBase) x (supplementDyadic 1000010) := by
  let L := prescribedChartBase
  have hL : ‖L‖ ≤ 1 := maskNorm true (fun i ↦ decide (i = 0))
  refine ⟨hf.1.comp x L.contDiff.contDiffAt, ?_⟩
  intro k hk
  have hi (j : ℕ) (_ : j ≤ k) (hj₀ : 1 ≤ j) : ‖iteratedFDeriv ℝ j L x‖ ≤ (1 : ℝ) ^ j :=
    (prescribedLinearPositiveOrderJet L x j hj₀).trans (pow_le_pow_left₀ (norm_nonneg L) hL j)
  apply (prescribedLocalCompositionBound L f x 3 k hk L.contDiff.contDiffAt hf.1
    (supplementDyadic 1000000) 1 (fun j hj ↦ hf.2 j (hj.trans hk)) hi).trans
  rw [one_pow, mul_one]
  have hfac : (k.factorial : ℝ) ≤ supplementDyadic 3 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 3 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  apply (mul_le_mul_of_nonneg_right hfac (dyadicPos 1000000).le).trans
  rw [dyadicMul]
  exact dyadicLe (by norm_num)

private theorem cubicApplyDyadic
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F →L[ℝ] G} {g : E → F} {x : E} {a b : ℤ}
    (hf : CubicJetBound f x (supplementDyadic a)) (hg : CubicJetBound g x (supplementDyadic b)) :
    CubicJetBound (fun z ↦ f z (g z)) x (supplementDyadic (3 + a + b)) := by
  apply (hf.clmApply hg (dyadicPos _).le (dyadicPos _).le).mono
  rw [show (8 : ℝ) = supplementDyadic 3 by norm_num [supplementDyadic], dyadicMul, dyadicMul]

set_option maxHeartbeats 1000000 in
theorem prescribedLeadingWeightFieldDerivativeBounds : PrescribedLeadingWeightFieldDerivativeBounds := by
  intro α c v qStar omega d hd q hq z ha hz
  let x : PrescribedWeightChartPoint := (q, z)
  let F := prescribedConjugatedReturn d
  let b := prescribedChartBase
  let V := prescribedWeightOneDirections
  let E := prescribedWeightTwoDirections
  let A := fderiv ℝ F ∘ b
  let B := fderiv ℝ (fderiv ℝ F) ∘ b
  have hbase : b x = (q, prescribedRawSheet (z 0)) := maskBase q z
  have hzero : ‖(![0, 0, 0, 0] : Fin 4 → ℝ)‖ +
      |(0 : ℝ)| + |(0 : ℝ)| ≤ supplementDyadic (-1000000) := by
    have hvec : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by funext i; fin_cases i <;> rfl
    rw [hvec, norm_zero, abs_zero, add_zero, add_zero]
    exact (dyadicPos _).le
  have hf := prescribedConjugatedReturnDerivativeBounds α c v qStar omega hd q hq
    (prescribedRawSheet (z 0)) ha hzero
  have hF : ContDiffAt ℝ 5 F (b x) ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j F (b x)‖ <
      supplementDyadic 1000000 := by
    rw [hbase]
    exact hf
  have hAraw : CubicJetBound (fderiv ℝ F) (b x) (supplementDyadic 1000000) := by
    refine ⟨hF.1.fderiv_right (by norm_num), ?_⟩
    intro j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact (hF.2 _ (by omega)).le
  have hBraw : CubicJetBound (fderiv ℝ (fderiv ℝ F)) (b x) (supplementDyadic 1000000) := by
    have h4 : ContDiffAt ℝ 4 (fderiv ℝ F) (b x) := hF.1.fderiv_right (by norm_num)
    refine ⟨h4.fderiv_right (by norm_num), ?_⟩
    intro j hj
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact (hF.2 _ (by omega)).le
  have hA := cubicCompMask (fderiv ℝ F) x hAraw
  have hB := cubicCompMask (fderiv ℝ (fderiv ℝ F)) x hBraw
  have hq4 : ‖q‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_le]
    unfold restartFourQInterval at hq
    constructor <;> linarith [hq.1, hq.2]
  let C := supplementDyadic 500002
  have hC₁ : (1 : ℝ) ≤ C := by
    dsimp only [C]
    simpa only [supplementDyadic, zpow_zero] using (dyadicLe (a := 0) (b := 500002) (by norm_num))
  have hx : ‖x‖ ≤ C := by
    rw [Prod.norm_def]
    apply max_le (hq4.trans ?_) hz
    rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
    exact dyadicLe (by norm_num)
  have hVn : ‖V‖ ≤ 1 := maskNorm false _
  have hEn : ‖E‖ ≤ 1 := maskNorm false _
  have hVsize : ‖V x‖ ≤ C := by
    apply (V.le_opNorm x).trans
    have h := mul_le_mul hVn hx (norm_nonneg x) zero_le_one
    simpa only [one_mul] using h
  have hEsize : ‖E x‖ ≤ C := by
    apply (E.le_opNorm x).trans
    have h := mul_le_mul hEn hx (norm_nonneg x) zero_le_one
    simpa only [one_mul] using h
  have hV : CubicJetBound V x C := CubicJetBound.linear V x C hC₁ hVn hVsize
  have hE : CubicJetBound E x C := CubicJetBound.linear E x C hC₁ hEn hEsize
  have hX (i : Fin 7) : CubicJetBound (prescribedChartCoordinate i) x C :=
    CubicJetBound.linear (prescribedChartCoordinate i) x C hC₁ (coordinateNorm i)
      ((norm_le_pi_norm z i).trans hz)
  have hAV : CubicJetBound (fun y ↦ A y (V y)) x (supplementDyadic 1500015) := cubicApplyDyadic hA hV
  have hAE : CubicJetBound (fun y ↦ A y (E y)) x (supplementDyadic 1500015) := cubicApplyDyadic hA hE
  have hBV : CubicJetBound (fun y ↦ B y (V y)) x (supplementDyadic 1500015) := cubicApplyDyadic hB hV
  have hBQ : CubicJetBound (fun y ↦ B y (V y) (V y)) x (supplementDyadic 2000020) := cubicApplyDyadic hBV hV
  have he (g : Fin 2) : CubicJetBound (fun _ : PrescribedWeightChartPoint ↦ prescribedExteriorUnit g) x
      (supplementDyadic 0) := by
    apply (CubicJetBound.const (prescribedExteriorUnit g) x).mono
    simpa only [supplementDyadic, zpow_zero] using exteriorUnitNorm g
  have hBE (g : Fin 2) :
      CubicJetBound (fun y ↦ B y (V y) (prescribedExteriorUnit g)) x (supplementDyadic 1500018) :=
    cubicApplyDyadic hBV (he g)
  let K := supplementDyadic 2000030
  have hCore (i : Fin 7) :
      CubicJetBound (fun y ↦ y.2 i + (B y (V y) (V y)).2 i / 2 + (A y (E y)).2 i) x K := by
    let L : PrescribedWeightChartPoint →L[ℝ] ℝ := (1 / 2 : ℝ) • prescribedChartCoordinate i
    have hL : ‖L‖ ≤ 1 := by
      dsimp only [L]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (coordinateNorm i) (by norm_num)
        _ ≤ _ := by norm_num
    have hb : CubicJetBound (fun y ↦ (B y (V y) (V y)).2 i / 2) x (supplementDyadic 2000020) := by
      have he : L ∘ (fun y ↦ B y (V y) (V y)) =
          fun y ↦ (B y (V y) (V y)).2 i / 2 := by
        funext y
        change (1 / 2 : ℝ) * (B y (V y) (V y)).2 i = (B y (V y) (V y)).2 i / 2
        ring
      rw [← he]
      exact hBQ.linearLeft L hL
    apply (((hX i).add hb).add (hAE.linearLeft (prescribedChartCoordinate i) (coordinateNorm i))).mono
    have hlarge := add_le_add (add_le_add
      (dyadicLe (a := 500002) (b := 2000020) (by norm_num)) (le_refl (supplementDyadic 2000020)))
      (dyadicLe (a := 1500015) (b := 2000020) (by norm_num))
    apply hlarge.trans
    have hquad : (3 : ℝ) * supplementDyadic 2000020 ≤ supplementDyadic 2 * supplementDyadic 2000020 :=
      mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic]) (dyadicPos _).le
    calc
      _ = (3 : ℝ) * supplementDyadic 2000020 := by ring
      _ ≤ _ := hquad
      _ = _ := dyadicMul 2 2000020
      _ ≤ _ := dyadicLe (by norm_num)
  have hExt (g : Fin 2) : CubicJetBound (fun y ↦ y.2 (prescribedChartExterior g) *
      (2 + (B y (V y) (prescribedExteriorUnit g)).2 (prescribedChartExterior g))) x K := by
    have hb := (hBE g).linearLeft (prescribedChartCoordinate (prescribedChartExterior g)) (coordinateNorm _)
    have hc : CubicJetBound (fun _ : PrescribedWeightChartPoint ↦ (2 : ℝ)) x 2 := by
      simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using CubicJetBound.const (2 : ℝ) x
    have hsum : CubicJetBound (fun y ↦ 2 + (B y (V y) (prescribedExteriorUnit g)).2 (prescribedChartExterior g))
        x (supplementDyadic 1500019) := by
      apply (hc.add hb).mono
      have h2 : (2 : ℝ) ≤ supplementDyadic 1500018 := by
        rw [← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
        exact dyadicLe (by norm_num)
      apply (add_le_add h2 le_rfl).trans
      rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic], dyadicMul]
      exact le_rfl
    apply ((hX (prescribedChartExterior g)).mul hsum (dyadicPos _).le (dyadicPos _).le).mono
    rw [show (8 : ℝ) = supplementDyadic 3 by norm_num [supplementDyadic], dyadicMul, dyadicMul]
    exact dyadicLe (by norm_num)
  have hCoord (i : Fin 7) : CubicJetBound (fun y ↦ prescribedLeadingWeightField d y i) x K := by
    fin_cases i
    · exact (hAV.linearLeft (prescribedChartCoordinate 0) (coordinateNorm 0)).mono (dyadicLe (by norm_num))
    · exact hCore 1
    · exact hCore 2
    · exact hCore 3
    · exact hCore 4
    · exact hExt 0
    · exact hExt 1
  refine ⟨contDiffAt_pi.mpr (fun i ↦ (hCoord i).1), fun k hk ↦ ?_⟩
  apply (prescribedLocalPiJetBound _ x 3 k hk K (dyadicPos _).le
    (fun i ↦ (hCoord i).1) (fun i ↦ (hCoord i).2 k hk)).trans_lt
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG