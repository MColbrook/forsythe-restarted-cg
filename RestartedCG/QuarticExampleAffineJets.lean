module

public import RestartedCG.QuarticExampleAffineJetsStatement
public import RestartedCG.QuarticExampleBarycentricJet
public import RestartedCG.QuarticExampleLocalComposition
public import RestartedCG.QuarticExampleRawAffineChart

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject Polynomial

private def ScalarJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) (A : ℝ) : Prop :=
  ContDiffAt ℝ 5 f x ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f x‖ ≤ A

private theorem ScalarJet.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {A B : ℝ} (hf : ScalarJet f x A) (h : A ≤ B) :
    ScalarJet f x B := ⟨hf.1, fun k hk ↦ (hf.2 k hk).trans h⟩

private theorem ScalarJet.add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {A B : ℝ} (hf : ScalarJet f x A) (hg : ScalarJet g x B) :
    ScalarJet (f + g) x (A + B) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro k hk
  rw [iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)) (hg.1.of_le (by exact_mod_cast hk))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem ScalarJet.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {A B : ℝ} (hf : ScalarJet f x A) (hg : ScalarJet g x B) :
    ScalarJet (f - g) x (A + B) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  intro k hk
  rw [iteratedFDeriv_sub_apply (hf.1.of_le (by exact_mod_cast hk)) (hg.1.of_le (by exact_mod_cast hk))]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem scalarLinearJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) (A : ℝ) (hA : 1 ≤ A) (hL : ‖L‖ ≤ 1) (hx : ‖L x‖ ≤ A) :
    ScalarJet L x A := by
  refine ⟨L.contDiff.contDiffAt, ?_⟩
  intro k hk
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ k =>
    apply (prescribedLinearPositiveOrderJet L x (k + 1) (by omega)).trans
    apply le_trans _ hA
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg L) hL (k + 1)

private theorem affineCoordinateNorm {n : ℕ} (i : Fin n) :
    ‖(ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))‖ ≤ 1 := by
  let L : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))
  change ‖L‖ ≤ 1
  apply L.opNorm_le_bound zero_le_one
  intro x
  change ‖x.2 i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using (norm_le_pi_norm x.2 i).trans (norm_snd_le x)

private theorem smallFactorial (k : ℕ) (hk : k ≤ 5) : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
  apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
  norm_num [supplementDyadic, Nat.factorial]

private theorem dyadicMul (a b : ℤ) :
    supplementDyadic a * supplementDyadic b = supplementDyadic (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

private theorem dyadicLe {a b : ℤ} (h : a ≤ b) : supplementDyadic a ≤ supplementDyadic b :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem positiveDyadic (a : ℤ) : 0 < supplementDyadic a := zpow_pos (by norm_num) a

private theorem scalarJetOfLinearComposition
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (g : F → ℝ) (x : E) (a : ℤ) (hL : ‖L‖ ≤ 1)
    (hg : ScalarJet g (L x) (supplementDyadic a)) :
    ScalarJet (g ∘ L) x (supplementDyadic (a + 7)) := by
  refine ⟨hg.1.comp x L.contDiff.contDiffAt, ?_⟩
  intro k hk
  apply (prescribedLocalCompositionBound L g x 5 k hk L.contDiff.contDiffAt hg.1
    (supplementDyadic a) 1 (fun j hj ↦ hg.2 j (hj.trans hk))
    (fun j _ hpos ↦ (prescribedLinearPositiveOrderJet L x j hpos).trans
      (pow_le_pow_left₀ (norm_nonneg L) hL j))).trans
  rw [one_pow, mul_one]
  exact (mul_le_mul_of_nonneg_right (smallFactorial k hk) (positiveDyadic _).le).trans_eq
    ((dyadicMul 7 a).trans (by rw [add_comm]))

set_option maxHeartbeats 1000000 in
theorem prescribedAffineReconstructionJet : PrescribedAffineReconstructionJet := by
  intro α c v qStar omega d q hq z hz
  let E := ℝ × (Fin 7 → ℝ)
  let x : E := (q, z)
  let qProj := ContinuousLinearMap.fst ℝ ℝ (Fin 7 → ℝ)
  let s (i : Fin 7) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ))
  let L : E →L[ℝ] ℝ × ℝ := qProj.prod (s 0)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro y
    change max ‖y.1‖ ‖y.2 0‖ ≤ 1 * ‖y‖
    rw [one_mul]
    exact max_le (norm_fst_le y) ((norm_le_pi_norm y.2 0).trans (norm_snd_le y))
  have hqSize : ‖q‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_le]
    unfold restartFourQInterval at hq
    constructor <;> linarith [hq.1, hq.2]
  have hqJet : ScalarJet qProj x 4 := scalarLinearJet qProj x 4 (by norm_num)
    (ContinuousLinearMap.norm_fst_le ..) hqSize
  have hs (i : Fin 7) : ScalarJet (s i) x 64 := scalarLinearJet (s i) x 64 (by norm_num)
    (affineCoordinateNorm i) ((norm_le_pi_norm z i).trans hz)
  have haSize : |z 0| ≤ 64 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z 0).trans hz
  let W (i : Fin 6) (qz : E) := restartFourWeightP d qz.1 (qz.2 0) i
  have hW (i : Fin 6) : ScalarJet (W i) x (supplementDyadic 5008) := by
    let g := fun y : ℝ × ℝ ↦ restartFourWeightP d y.1 y.2 i
    obtain ⟨hg, _, hb⟩ := prescribedBarycentricDerivativeBounds α c v qStar omega q hq (z 0) haSize i
    have hj : ScalarJet g (L x) (supplementDyadic 5001) := by
      refine ⟨hg, fun k hk ↦ ?_⟩
      apply le_of_lt
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hb k hk)
    exact scalarJetOfLinearComposition L g x 5001 hL hj
  let B := supplementDyadic 5012
  have hb1 : supplementDyadic 5008 + 64 ≤ B := by
    have hsmall : (64 : ℝ) ≤ supplementDyadic 5008 := by
      rw [show (64 : ℝ) = supplementDyadic 6 by norm_num [supplementDyadic]]
      exact dyadicLe (by norm_num)
    apply (add_le_add le_rfl hsmall).trans
    rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic], dyadicMul]
    exact dyadicLe (by norm_num)
  have hb6 : supplementDyadic 5008 + 64 + 64 + 64 + 64 + 64 + 64 ≤ B := by
    have hsmall : (384 : ℝ) ≤ supplementDyadic 5008 := by
      apply (show (384 : ℝ) ≤ supplementDyadic 9 by norm_num [supplementDyadic]).trans
      exact dyadicLe (by norm_num)
    apply (show supplementDyadic 5008 + 64 + 64 + 64 + 64 + 64 + 64 ≤
      supplementDyadic 5008 + supplementDyadic 5008 by linarith only [hsmall]).trans
    rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic], dyadicMul]
    exact dyadicLe (by norm_num)
  have hB64 : (64 : ℝ) ≤ B := by linarith only [hb1, (positiveDyadic 5008).le]
  let f := prescribedJointChartInv d
  have hCoord (i : Fin 8) : ScalarJet (fun y ↦ (f y).2 i) x B := by
    fin_cases i
    · exact (hW 0).mono (dyadicLe (by norm_num))
    · exact ((hW 1).add (hs 1)).mono hb1
    · exact ((hW 2).add (hs 2)).mono hb1
    · exact ((hW 3).add (hs 3)).mono hb1
    · exact ((hW 4).add (hs 4)).mono hb1
    · exact (((((((hW 5).sub (hs 1)).sub (hs 2)).sub (hs 3)).sub (hs 4)).sub (hs 5)).sub (hs 6)).mono hb6
    · exact (hs 5).mono hB64
    · exact (hs 6).mono hB64
  have hP : ContDiffAt ℝ 5 (fun y ↦ (f y).2) x := contDiffAt_pi.mpr fun i ↦ (hCoord i).1
  have hF : ContDiffAt ℝ 5 f x := hqJet.1.prodMk hP
  refine ⟨hF, fun k hk ↦ ?_⟩
  apply prescribedProductJetBound f x 5 k hk B (positiveDyadic _).le hF
  · exact (hqJet.mono ((by norm_num : (4 : ℝ) ≤ 64).trans hB64)).2 k hk
  · exact prescribedLocalPiJetBound (fun y ↦ (f y).2) x 5 k hk B (positiveDyadic _).le
      (fun i ↦ (hCoord i).1) (fun i ↦ (hCoord i).2 k hk)

set_option maxHeartbeats 1000000 in
theorem prescribedAffineCoordinateJet : PrescribedAffineCoordinateJet := by
  intro α c v qStar omega d q hq w hw
  let E := ℝ × (Fin 8 → ℝ)
  let x : E := (q, w)
  let qProj := ContinuousLinearMap.fst ℝ ℝ (Fin 8 → ℝ)
  let wProj (i : Fin 8) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))
  let L : E →L[ℝ] ℝ × ℝ := qProj.prod 0
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro y
    change max ‖y.1‖ ‖(0 : ℝ)‖ ≤ 1 * ‖y‖
    rw [norm_zero, max_eq_left (norm_nonneg _), one_mul]
    exact norm_fst_le y
  have hqSize : ‖q‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_le]
    unfold restartFourQInterval at hq
    constructor <;> linarith [hq.1, hq.2]
  have hqJet : ScalarJet qProj x 4 := scalarLinearJet qProj x 4 (by norm_num)
    (ContinuousLinearMap.norm_fst_le ..) hqSize
  have hwJet (i : Fin 8) : ScalarJet (wProj i) x 2 := scalarLinearJet (wProj i) x 2 (by norm_num)
    (affineCoordinateNorm i) ((norm_le_pi_norm w i).trans hw)
  let W₀ (y : E) := restartFourWeightP d y.1 0 0
  let s (y : E) := prescribedChartSlopeValue d y.1
  have coreAtZero := prescribedBarycentricDerivativeBounds α c v qStar omega q hq 0 (by norm_num) 0
  have hW₀ : ScalarJet W₀ x (supplementDyadic 5008) := by
    let g := fun y : ℝ × ℝ ↦ restartFourWeightP d y.1 y.2 0
    have hj : ScalarJet g (L x) (supplementDyadic 5001) := by
      refine ⟨coreAtZero.1, fun k hk ↦ ?_⟩
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt (coreAtZero.2.2 k hk)).le
    exact scalarJetOfLinearComposition L g x 5001 hL hj
  have hs : ScalarJet s x (supplementDyadic 5008) := by
    let g := fun y : ℝ × ℝ ↦ prescribedCoreWeightSlope d 0 y.1
    have hj : ScalarJet g (L x) (supplementDyadic 5001) := by
      refine ⟨coreAtZero.2.1, fun k hk ↦ ?_⟩
      exact ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt (coreAtZero.2.2 k hk)).le
    exact scalarJetOfLinearComposition L g x 5001 hL hj
  have hsMin : 1 / 16 < s x := (prescribedRawAffineChart α c v qStar omega q hq).1
  have hsPos : 0 < s x := (by norm_num : (0 : ℝ) < 1 / 16).trans hsMin
  have hsδ : supplementDyadic (-80) < s x := (by norm_num [supplementDyadic] :
    supplementDyadic (-80) < 1 / 16).trans hsMin
  let inv := fun y ↦ 1 / s y
  let B := supplementDyadic 5008
  have hB₁ : 1 ≤ B := by
    dsimp only [B]
    simpa only [supplementDyadic, zpow_zero] using (dyadicLe (a := 0) (b := 5008) (by norm_num))
  have hi : ContDiffAt ℝ 5 inv x := contDiffAt_const.div hs.1 hsPos.ne'
  have hiB (k : ℕ) (hk : k ≤ 5) :
      ‖iteratedFDeriv ℝ k inv x‖ ≤ supplementDyadic 494 * B ^ k := by
    apply (localOneDivDerivativeBounds s x hs.1 hsPos.ne' (supplementDyadic 487) B hB₁
      (prescribedScalarReciprocalAboveMargin (s x) hsδ) hs.2 k hk).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hB₁) _)
    exact (mul_le_mul_of_nonneg_right (smallFactorial k hk) (positiveDyadic 487).le).trans_eq
      (dyadicMul 7 487)
  let A := fun y ↦ ((wProj 0) y - W₀ y) / s y
  let num : E → ℝ := (fun y ↦ (wProj 0) y) - W₀
  have hn : ScalarJet num x (supplementDyadic 5009) := by
    apply ((hwJet 0).sub hW₀).mono
    have h2 : (2 : ℝ) ≤ B := by
      rw [← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
      exact dyadicLe (by norm_num)
    apply (add_le_add h2 (le_refl B)).trans
    rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
    exact (dyadicMul 1 5008).le
  have ha : ContDiffAt ℝ 5 A x := hn.1.div hs.1 hsPos.ne'
  have haJet (k : ℕ) (hk : k ≤ 5) :
      ‖iteratedFDeriv ℝ k A x‖ ≤ supplementDyadic (5503 + 5009 * (k : ℤ)) := by
    have he : A = fun y ↦ num y * inv y := by funext y; simp [A, num, inv, div_eq_mul_inv]
    rw [he]
    have hnB (j : ℕ) (hj : j ≤ 5) : ‖iteratedFDeriv ℝ j num x‖ ≤ supplementDyadic 5009 * (1 : ℝ) ^ j := by
      simpa only [one_pow, mul_one] using hn.2 j hj
    apply (prescribedLocalWeightedDerivativeProduct _ num inv x 5
      (supplementDyadic 5009) (supplementDyadic 494) 1 B hn.1 hi (positiveDyadic _).le
      (positiveDyadic _).le zero_le_one (zero_le_one.trans hB₁) hnB hiB k hk).trans
    have hsum : 1 + B ≤ supplementDyadic 5009 := by
      apply (add_le_add hB₁ (le_refl B)).trans
      rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
      exact (dyadicMul 1 5008).le
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum k)
      (mul_nonneg (positiveDyadic _).le (positiveDyadic _).le)).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  let ξ := restartFourCoreRoot d q 0
  have hξ : |ξ| ≤ 5 := by
    have h := (prescribedSpectralDerivativeBounds q hq (rawCoreIndex 0)).1
    change ξ + 5 ∈ Set.Ioo (1 : ℝ) 10 at h
    rw [abs_le]
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hval : W₀ x = -ξ * s x := by
    change (ξ - 0) * (restartFourQ q).eval ξ / (restartFourDelta d q).derivative.eval ξ =
      -ξ * (-((restartFourQ q).eval ξ) / (restartFourDelta d q).derivative.eval ξ)
    simp only [sub_zero]
    rw [← mul_div_assoc, neg_mul_neg]
  have hAval : A x = ξ + w 0 / s x := by
    change (w 0 - W₀ x) / s x = _
    rw [hval]
    field_simp [hsPos.ne']
    ring
  have haSize : |A x| ≤ 64 := by
    rw [hAval]
    have hw₀ : |w 0| ≤ 2 := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm w 0).trans hw
    have hsecond : |w 0 / s x| ≤ 32 := by
      rw [abs_div, abs_of_pos hsPos, div_le_iff₀ hsPos]
      linarith only [hw₀, hsMin]
    apply (abs_add_le _ _).trans
    linarith only [hξ, hsecond]
  let g : E → ℝ × ℝ := fun y ↦ (y.1, A y)
  have hg : ContDiffAt ℝ 5 g x := hqJet.1.prodMk ha
  let R := supplementDyadic 10512
  have hgB (j : ℕ) (hj : j ≤ 5) (hj₀ : 1 ≤ j) : ‖iteratedFDeriv ℝ j g x‖ ≤ R ^ j := by
    apply prescribedProductJetBound g x 5 j hj _ (pow_nonneg (positiveDyadic _).le _) hg
    · apply (hqJet.2 j hj).trans
      calc
        (4 : ℝ) = supplementDyadic 2 := by norm_num [supplementDyadic]
        _ ≤ supplementDyadic (10512 * (j : ℤ)) := dyadicLe (by omega)
        _ = R ^ j := by dsimp only [R, supplementDyadic]; rw [← zpow_natCast, ← zpow_mul]
    · apply (haJet j hj).trans
      dsimp only [R, supplementDyadic]
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  let W (i : Fin 6) (y : E) := restartFourWeightP d y.1 (A y) i
  have hW (i : Fin 6) : ContDiffAt ℝ 5 (W i) x ∧ ∀ k ≤ 5,
      ‖iteratedFDeriv ℝ k (W i) x‖ ≤ supplementDyadic (5008 + 10512 * (k : ℤ)) := by
    let fn := fun y : ℝ × ℝ ↦ restartFourWeightP d y.1 y.2 i
    obtain ⟨hfn, _, hfb⟩ := prescribedBarycentricDerivativeBounds α c v qStar omega q hq (A x) haSize i
    have hf : ContDiffAt ℝ 5 fn (g x) := hfn
    refine ⟨hf.comp x hg, fun k hk ↦ ?_⟩
    have hC (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j fn (g x)‖ ≤ supplementDyadic 5001 :=
      ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hfb j (hj.trans hk))).le
    apply (prescribedLocalCompositionBound g fn x 5 k hk hg hf _ R hC
      (fun j hj hj₀ ↦ hgB j (hj.trans hk) hj₀)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (smallFactorial k hk)
      (positiveDyadic 5001).le) (pow_nonneg (positiveDyadic _).le _)).trans
    dsimp only [R, supplementDyadic]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  let f := prescribedJointChart d
  have hCoord (i : Fin 7) : ContDiffAt ℝ 5 (fun y ↦ (f y).2 i) x := by
    fin_cases i
    · exact ha
    · exact (hwJet 1).1.sub (hW 1).1
    · exact (hwJet 2).1.sub (hW 2).1
    · exact (hwJet 3).1.sub (hW 3).1
    · exact (hwJet 4).1.sub (hW 4).1
    · exact (hwJet 6).1
    · exact (hwJet 7).1
  have hP : ContDiffAt ℝ 5 (fun y ↦ (f y).2) x := contDiffAt_pi.mpr hCoord
  have hF : ContDiffAt ℝ 5 f x := hqJet.1.prodMk hP
  refine ⟨hF, fun k hk ↦ ?_⟩
  let Bk := supplementDyadic (5013 + 10512 * (k : ℤ))
  have h4 : (4 : ℝ) ≤ Bk := by
    rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
    exact dyadicLe (by omega)
  have h2 := (show (2 : ℝ) ≤ 4 by norm_num).trans h4
  have hsub (i : Fin 6) (j : Fin 8) :
      ‖iteratedFDeriv ℝ k ((fun y ↦ (wProj j) y) - W i) x‖ ≤ Bk := by
    rw [iteratedFDeriv_sub_apply ((hwJet j).1.of_le (by exact_mod_cast hk))
      ((hW i).1.of_le (by exact_mod_cast hk))]
    apply ((norm_sub_le _ _).trans (add_le_add ((hwJet j).2 k hk) ((hW i).2 k hk))).trans
    have he : (2 : ℝ) ≤ supplementDyadic (5008 + 10512 * (k : ℤ)) := by
      rw [← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
      exact dyadicLe (by omega)
    apply (add_le_add he le_rfl).trans
    rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic], dyadicMul]
    exact dyadicLe (by omega)
  have hBound (i : Fin 7) : ‖iteratedFDeriv ℝ k (fun y ↦ (f y).2 i) x‖ ≤ Bk := by
    fin_cases i
    · change ‖iteratedFDeriv ℝ k A x‖ ≤ Bk
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        apply haSize.trans
        rw [show (64 : ℝ) = supplementDyadic 6 by norm_num [supplementDyadic]]
        exact dyadicLe (by norm_num)
      | succ k =>
        exact (haJet (k + 1) hk).trans (dyadicLe (by omega))
    · exact hsub 1 1
    · exact hsub 2 2
    · exact hsub 3 3
    · exact hsub 4 4
    · exact ((hwJet 6).2 k hk).trans h2
    · exact ((hwJet 7).2 k hk).trans h2
  apply prescribedProductJetBound f x 5 k hk Bk (positiveDyadic _).le hF
  · exact ((hqJet.2 k hk).trans h4)
  · exact prescribedLocalPiJetBound (fun y ↦ (f y).2) x 5 k hk Bk (positiveDyadic _).le hCoord hBound

end ForsytheCG