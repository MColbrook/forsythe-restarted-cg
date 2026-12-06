module

public import RestartedCG.QuarticExampleBarycentricJetStatement
public import RestartedCG.QuarticExampleRawChartRegularity
public import RestartedCG.QuarticExampleLocalProductFamily
public import RestartedCG.QuarticExampleReciprocalDerivatives

@[expose] public section


open scoped BigOperators Classical ContDiff
open Set

namespace ForsytheCG

open ProofProject Polynomial

private theorem projectedNodeJet (q a : ℝ) (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    let f := fun z : ℝ × ℝ ↦ prescribedParametricNode i z.1
    ContDiffAt ℝ 5 f (q, a) ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f (q, a)‖ ≤
      16 * supplementDyadic 120 ^ k := by
  let s := restartFourQInterval ×ˢ (Set.univ : Set ℝ)
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let n := prescribedParametricNode i
  have hn := (prescribedSpectralDerivativeBounds q hq i).2
  have hAt : ContDiffAt ℝ 5 (n ∘ p) (q, a) := hn.1.contDiffAt.comp (q, a) p.contDiff.contDiffAt
  refine ⟨hAt, ?_⟩
  intro k hk
  have hu : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  have hs : UniqueDiffOn ℝ s := hu.prod uniqueDiffOn_univ
  have hx : (q, a) ∈ s := ⟨hq, trivial⟩
  have hnOn : ContDiffOn ℝ 5 n restartFourQInterval :=
    fun t ht ↦ (prescribedSpectralDerivativeBounds t ht i).2.1.contDiffAt.contDiffWithinAt
  have hpre : p ⁻¹' restartFourQInterval = s := by
    ext t
    simp [s, p]
  have hp : UniqueDiffOn ℝ (p ⁻¹' restartFourQInterval) := by simpa only [hpre] using hs
  have hh := p.iteratedFDerivWithin_comp_right hnOn hu hp
    (show p (q, a) ∈ restartFourQInterval from hq) (i := k) (by exact_mod_cast hk)
  rw [hpre] at hh
  change ‖iteratedFDeriv ℝ k (n ∘ p) (q, a)‖ ≤ _
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hAt.of_le (by exact_mod_cast hk)) hx, hh]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpPow : ‖p‖ ^ k ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg p) (ContinuousLinearMap.norm_fst_le ..) k
  have hnB : ‖iteratedFDerivWithin ℝ k n restartFourQInterval q‖ ≤ 16 * supplementDyadic 120 ^ k := by
    have hk' : (k : ℕ∞ω) ≤ 5 := by exact_mod_cast hk
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hn.1.contDiffAt.of_le hk') hq]
    exact hn.2 k hk
  change ‖iteratedFDerivWithin ℝ k n restartFourQInterval q‖ * ‖p‖ ^ k ≤ _
  simpa only [mul_one] using mul_le_mul hnB hpPow (pow_nonneg (norm_nonneg _) _) (by
    unfold supplementDyadic
    positivity)

private theorem affineScalarJet
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (b : ℝ) (x : E) (hL : ‖L‖ ≤ 1) (hvalue : |L x + b| ≤ 128) :
    let f := fun z ↦ L z + b
    ContDiffAt ℝ 5 f x ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f x‖ ≤ 128 *
      (supplementDyadic 120) ^ k := by
  let g := fun _ : E ↦ b
  have hLAt : ContDiffAt ℝ 5 L x := L.contDiff.contDiffAt
  have hg : ContDiffAt ℝ 5 g x := contDiffAt_const
  refine ⟨hLAt.add hg, ?_⟩
  intro k hk
  have hD : 1 ≤ supplementDyadic 120 := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (120 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  cases k with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using hvalue
  | succ k =>
    change ‖iteratedFDeriv ℝ k.succ ((fun z ↦ L z) + g) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (hLAt.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk)),
      iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
    have hPow : 1 ≤ supplementDyadic 120 ^ k.succ := one_le_pow₀ hD
    apply le_trans _ (show (1 : ℝ) ≤ 128 * supplementDyadic 120 ^ k.succ by nlinarith only [hPow])
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_one, L.fderiv] using hL
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      have he : fderiv ℝ (fun z ↦ L z) = fun _ ↦ L := funext fun _ ↦ L.fderiv
      rw [he, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      norm_num

private theorem normSubtractJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x : E) (D : ℝ) (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x)
    (hb₁ : ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f x‖ ≤ 128 * D ^ k)
    (hb₂ : ∀ k ≤ 5, ‖iteratedFDeriv ℝ k g x‖ ≤ 128 * D ^ k) :
    ContDiffAt ℝ 5 (f - g) x ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (f - g) x‖ ≤ 256 * D ^ k := by
  refine ⟨hf.sub hg, ?_⟩
  intro k hk
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := norm_sub_le _ _
    _ ≤ 128 * D ^ k + 128 * D ^ k := add_le_add (hb₁ k hk) (hb₂ k hk)
    _ = _ := by ring

private theorem scalarReciprocalOutsideUnit (x : ℝ) (hx : 1 ≤ |x|) :
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ 1 / t) x‖ ≤ supplementDyadic 7 := by
  intro k hk
  have hval : 0 < |x| := zero_lt_one.trans_le hx
  have hinv : |x|⁻¹ ≤ 1 := by
    simpa only [inv_one] using (inv_le_inv₀ hval zero_lt_one).mpr hx
  have hpow : |x|⁻¹ ^ (k + 1) ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hval.le) hinv (k + 1)
  have heq := iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ (Set.mem_univ x)
  rw [iteratedDerivWithin_univ] at heq
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, heq]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [show (-1 : ℤ) - (k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, abs_zpow, zpow_neg,
    zpow_natCast, ← inv_pow]
  have hf : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  simpa only [mul_one] using mul_le_mul hf hpow (by positivity) (zpow_pos (by norm_num) _).le

private theorem smallProductJet {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (x : E) (s : Finset ι) (hs : s.card ≤ 5)
    (hf : ∀ i, ContDiffAt ℝ 5 (f i) x)
    (hb : ∀ i k, k ≤ 5 → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ 256 * (supplementDyadic 120) ^ k) :
    ContDiffAt ℝ 5 (fun z ↦ ∏ i ∈ s, f i z) x ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun z ↦ ∏ i ∈ s, f i z) x‖ ≤ supplementDyadic 700 := by
  have h := prescribedLocalWeightedDerivativeFiniteProduct f x 256 (supplementDyadic 120)
    (by norm_num) (zpow_pos (by norm_num) _).le hf hb s
  refine ⟨h.1, ?_⟩
  intro k hk
  apply (h.2 k hk).trans
  have hC : (256 : ℝ) ^ s.card ≤ supplementDyadic 40 :=
    (pow_le_pow_right₀ (by norm_num) hs).trans (by norm_num [supplementDyadic])
  have hR : (s.card : ℝ) * supplementDyadic 120 ≤ supplementDyadic 123 := by
    refine (mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ 8 by exact_mod_cast hs.trans (by decide))
      (zpow_pos (by norm_num) _).le).trans_eq ?_
    rw [show (8 : ℝ) = supplementDyadic 3 by norm_num [supplementDyadic]]
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have hR₁ : 1 ≤ supplementDyadic 123 := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (123 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hpow : ((s.card : ℝ) * supplementDyadic 120) ^ k ≤ supplementDyadic 615 := by
    apply (pow_le_pow_left₀ (by unfold supplementDyadic; positivity) hR k).trans
    apply (pow_le_pow_right₀ hR₁ hk).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul]
    exact le_rfl
  apply (mul_le_mul hC hpow (by unfold supplementDyadic; positivity) (zpow_pos (by norm_num) _).le).trans
  unfold supplementDyadic
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
theorem prescribedBarycentricDerivativeBounds : PrescribedBarycentricDerivativeBounds := by
  intro α c v qStar omega d q hq a ha i W S
  let x : ℝ × ℝ := (q, a)
  let D := supplementDyadic 120
  let p (j : Fin 6) (z : ℝ × ℝ) := prescribedParametricNode (rawCoreIndex j) z.1
  have hp (j : Fin 6) : ContDiffAt ℝ 5 (p j) x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (p j) x‖ ≤ 128 * D ^ k := by
    have h := projectedNodeJet q a hq (rawCoreIndex j)
    refine ⟨h.1, fun k hk ↦ (h.2 k hk).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zpow_pos (by norm_num) _).le _)
  let ra : ℝ × ℝ → ℝ := fun z ↦ z.2 + 5
  let r : Fin 4 → (ℝ × ℝ) → ℝ := Fin.cons (fun z ↦ z.1 + 5)
    (fun j _ ↦ restartFourQFixedRoot j + 5)
  have hra : ContDiffAt ℝ 5 ra x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k ra x‖ ≤ 128 * D ^ k := by
    apply affineScalarJet (ContinuousLinearMap.snd ℝ ℝ ℝ) 5 x (ContinuousLinearMap.norm_snd_le ..)
    change |a + 5| ≤ 128
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5)]; linarith only [ha])
  have hr (j : Fin 4) : ContDiffAt ℝ 5 (r j) x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (r j) x‖ ≤ 128 * D ^ k := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · apply affineScalarJet (ContinuousLinearMap.fst ℝ ℝ ℝ) 5 x (ContinuousLinearMap.norm_fst_le ..)
      change |q + 5| ≤ 128
      rw [abs_le]
      unfold restartFourQInterval at hq
      constructor <;> linarith [hq.1, hq.2]
    · change ContDiffAt ℝ 5 (fun _ : ℝ × ℝ ↦ restartFourQFixedRoot k + 5) x ∧
        ∀ j ≤ 5, ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ ↦ restartFourQFixedRoot k + 5) x‖ ≤ 128 * D ^ j
      have hb : |restartFourQFixedRoot k + 5| ≤ 128 := by
        rw [abs_le]
        fin_cases k <;> norm_num [restartFourQFixedRoot, Matrix.cons_val_two]
      have hh := affineScalarJet (0 : (ℝ × ℝ) →L[ℝ] ℝ) (restartFourQFixedRoot k + 5) x (by simp)
        (by simpa only [ContinuousLinearMap.zero_apply, zero_add] using hb)
      simpa only [ContinuousLinearMap.zero_apply, zero_add] using hh
  let dFactor (j : Fin 6) := p i - p j
  let nFactor (j : Fin 4) := p i - r j
  let wFactor : Fin 5 → (ℝ × ℝ) → ℝ := Fin.cons (p i - ra) nFactor
  let Δ := fun z ↦ ∏ j ∈ Finset.univ.erase i, dFactor j z
  let Q := fun z ↦ ∏ j : Fin 4, nFactor j z
  let N := fun z ↦ ∏ j : Fin 5, wFactor j z
  have hDfactor (j : Fin 6) := normSubtractJets (p i) (p j) x D (hp i).1 (hp j).1 (hp i).2 (hp j).2
  have hNfactor (j : Fin 4) := normSubtractJets (p i) (r j) x D (hp i).1 (hr j).1 (hp i).2 (hr j).2
  have hWfactor (j : Fin 5) :
      ContDiffAt ℝ 5 (wFactor j) x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (wFactor j) x‖ ≤ 256 * D ^ k := by
    refine Fin.cases ?_ hNfactor j
    exact normSubtractJets (p i) ra x D (hp i).1 hra.1 (hp i).2 hra.2
  have hΔ := smallProductJet dFactor x (Finset.univ.erase i) (by simp) (fun j ↦ (hDfactor j).1)
    (fun j ↦ (hDfactor j).2)
  have hQ := smallProductJet nFactor x Finset.univ (by simp) (fun j ↦ (hNfactor j).1)
    (fun j ↦ (hNfactor j).2)
  have hN := smallProductJet wFactor x Finset.univ (by simp) (fun j ↦ (hWfactor j).1)
    (fun j ↦ (hWfactor j).2)
  have hnode (z : ℝ × ℝ) (j : Fin 6) : p j z = restartFourCoreRoot d z.1 j + 5 := by
    fin_cases j <;> rfl
  have hexD (z : ℝ × ℝ) : Δ z =
      (restartFourDelta d z.1).derivative.eval (restartFourCoreRoot d z.1 i) := by
    unfold restartFourDelta
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin 6 ↦ X - C (restartFourCoreRoot d z.1 j)) (Finset.mem_univ i)]
    simp [Δ, dFactor, hnode, derivative_mul, eval_prod]
  have hexQ (z : ℝ × ℝ) : Q z = (restartFourQ z.1).eval (restartFourCoreRoot d z.1 i) := by
    simp only [Q, Fin.prod_univ_succ, nFactor, Pi.sub_apply, r, Fin.cons_zero, Fin.cons_succ, hnode,
      restartFourQ, eval_prod, eval_sub, eval_X, eval_C, eval_mul]
    ring
  have hexN (z : ℝ × ℝ) :
      N z = (restartFourCoreRoot d z.1 i - z.2) * (restartFourQ z.1).eval (restartFourCoreRoot d z.1 i) := by
    change (∏ j, wFactor j z) = _
    rw [Fin.prod_univ_succ]
    change (p i z - ra z) * Q z = _
    rw [hexQ, hnode]
    dsimp only [ra]
    ring
  have hgap := prescribedCoreSpectralGaps (fun j ↦ prescribedParametricNode j q)
    (prescribedParametricNodeBoxes q hq)
  have hDeltaOne : 1 ≤ |Δ x| := by
    change 1 ≤ |∏ j ∈ Finset.univ.erase i, dFactor j x|
    rw [Finset.abs_prod]
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := fun _ ↦ (1 : ℝ))
      (g := fun j ↦ |dFactor j x|) (fun j _ ↦ zero_le_one) (fun j hj ↦
        (hgap i j (Finset.ne_of_mem_erase hj).symm).le)
    simpa only [Finset.prod_const_one] using hprod
  have hDeltaNonzero : Δ x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hDeltaOne)
  let B := supplementDyadic 700
  let inv := fun z ↦ 1 / Δ z
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (700 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hInv : ContDiffAt ℝ 5 inv x := contDiffAt_const.div hΔ.1 hDeltaNonzero
  have hInvB (k : ℕ) (hk : k ≤ 5) :
      ‖iteratedFDeriv ℝ k inv x‖ ≤ supplementDyadic 14 * B ^ k := by
    apply (localOneDivDerivativeBounds Δ x hΔ.1 hDeltaNonzero (supplementDyadic 7) B hB
      (scalarReciprocalOutsideUnit (Δ x) hDeltaOne) hΔ.2 k hk).trans
    have hf : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
      apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
      norm_num [supplementDyadic, Nat.factorial]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hB) _)
    exact (mul_le_mul_of_nonneg_right hf (zpow_pos (by norm_num) _).le).trans_eq (by norm_num [supplementDyadic])
  have quotient (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ 5 f x)
      (hb : ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
      ContDiffAt ℝ 5 (fun z ↦ f z / Δ z) x ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun z ↦ f z / Δ z) x‖ < supplementDyadic 5000 := by
    refine ⟨hf.div hΔ.1 hDeltaNonzero, ?_⟩
    intro k hk
    have he : (fun z ↦ f z / Δ z) = (fun z ↦ f z * inv z) := by
      funext z
      simp [inv, div_eq_mul_inv]
    rw [he]
    have hb₁ (j : ℕ) (hj : j ≤ 5) : ‖iteratedFDeriv ℝ j f x‖ ≤ B * (1 : ℝ) ^ j := by
      simpa only [one_pow, mul_one] using hb j hj
    apply (prescribedLocalWeightedDerivativeProduct _ f inv x 5 B (supplementDyadic 14)
      1 B hf hInv (zero_le_one.trans hB) (zpow_pos (by norm_num) _).le
      zero_le_one (zero_le_one.trans hB) hb₁ hInvB k hk).trans_lt
    have hsum : 1 + B ≤ supplementDyadic 701 := by
      apply (add_le_add hB (le_refl B)).trans
      rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
      dsimp only [B, supplementDyadic]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact le_rfl
    have hpow : (1 + B) ^ k ≤ supplementDyadic 3505 := by
      have h701 : 1 ≤ supplementDyadic 701 := (le_add_of_nonneg_right (zero_le_one.trans hB)).trans hsum
      apply (pow_le_pow_left₀ (by positivity) hsum k).trans
      apply (pow_le_pow_right₀ h701 hk).trans
      unfold supplementDyadic
      rw [← zpow_natCast, ← zpow_mul]
      exact le_rfl
    apply (mul_le_mul_of_nonneg_left hpow (mul_nonneg (zero_le_one.trans hB) (zpow_pos (by norm_num) _).le)).trans_lt
    dsimp only [B, supplementDyadic]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have eW : W = fun z ↦ N z / Δ z := by
    funext z
    rw [hexN, hexD]
    rfl
  have eS : S = fun z ↦ -(Q z / Δ z) := by
    funext z
    rw [hexQ, hexD]
    simp only [S, prescribedCoreWeightSlope, neg_div]
  rw [eW, eS]
  have Wb := quotient N hN.1 hN.2
  have Sb := quotient Q hQ.1 hQ.2
  refine ⟨Wb.1, Sb.1.neg, ?_⟩
  intro k hk
  change ‖iteratedFDeriv ℝ k (fun z ↦ N z / Δ z) x‖ +
    ‖iteratedFDeriv ℝ k (-(fun z ↦ Q z / Δ z)) x‖ < _
  rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  apply (add_lt_add (Wb.2 k hk) (Sb.2 k hk)).trans_le
  rw [← two_mul, ← show supplementDyadic 1 = (2 : ℝ) by norm_num [supplementDyadic]]
  unfold supplementDyadic
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG