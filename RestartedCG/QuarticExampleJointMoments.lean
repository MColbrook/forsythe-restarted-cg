module

public import RestartedCG.QuarticExampleJointMomentsStatement
public import RestartedCG.QuarticExampleSpectralDerivatives
public import RestartedCG.QuarticExampleWeightedDerivative

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject

theorem prescribedMomentWeightedPower
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    (f : E → ℝ) (hf : ContDiffOn ℝ 5 f s) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ k ≤ 5, ‖iteratedFDerivWithin ℝ k f s x‖ ≤ C * D ^ k) :
    ∀ r k : ℕ, k ≤ 5 →
      ‖iteratedFDerivWithin ℝ k (fun z ↦ (f z) ^ r) s x‖ ≤ C ^ r * (r * D) ^ k := by
  intro r
  induction r with
  | zero =>
    intro k hk
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k => simp [iteratedFDerivWithin_succ_const]
  | succ r ih =>
    intro k hk
    have hp := prescribedWeightedDerivativeProduct E (fun z ↦ f z ^ r) f s x 5
      (C ^ r) C (r * D) D (hf.pow r) hf hs hx
      (pow_nonneg hC _) hC (by positivity) hD ih hb k hk
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using hp

theorem prescribedJointNodeDerivativesWithin (i : Fin 8) (q : ℝ) (w : Fin 8 → ℝ)
    (hq : q ∈ restartFourQInterval) :
    let s := restartFourQInterval ×ˢ (Set.univ : Set (Fin 8 → ℝ))
    ContDiffOn ℝ 5 (fun z : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i z.1) s ∧
    (∀ k ≤ 5, ‖iteratedFDerivWithin ℝ k (fun z : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i z.1)
        s (q, w)‖ ≤ 16 * (supplementDyadic 120) ^ k) := by
  let s := restartFourQInterval ×ˢ (Set.univ : Set (Fin 8 → ℝ))
  let π := ContinuousLinearMap.fst ℝ ℝ (Fin 8 → ℝ)
  have hu : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  have hs : UniqueDiffOn ℝ s := hu.prod uniqueDiffOn_univ
  have hRoot : ContDiffOn ℝ 5 (prescribedParametricNode i) restartFourQInterval :=
    fun q hq ↦ (prescribedSpectralDerivativeBounds q hq i).2.1.contDiffAt.contDiffWithinAt
  have hMap : Set.MapsTo π s restartFourQInterval := fun _ hp ↦ hp.1
  refine ⟨hRoot.comp π.contDiff.contDiffOn hMap, ?_⟩
  intro k hk
  have hpre : π ⁻¹' restartFourQInterval = s := by
    ext t
    simp [π, s]
  have hs' : UniqueDiffOn ℝ (π ⁻¹' restartFourQInterval) := by simpa only [hpre] using hs
  have hc := π.iteratedFDerivWithin_comp_right hRoot hu hs'
    (show π (q, w) ∈ restartFourQInterval from hq) (i := k) (by exact_mod_cast hk)
  rw [hpre] at hc
  change ‖iteratedFDerivWithin ℝ k (prescribedParametricNode i ∘ π) s (q, w)‖ ≤ _
  rw [hc]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn : ‖π‖ ^ k ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg π) (ContinuousLinearMap.norm_fst_le ..) k
  have huNorm : ‖iteratedFDerivWithin ℝ k (prescribedParametricNode i) restartFourQInterval q‖ ≤
      16 * (supplementDyadic 120) ^ k := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
      (prescribedSpectralDerivativeBounds q hq i).2.1.contDiffAt hq]
    exact (prescribedSpectralDerivativeBounds q hq i).2.2 k hk
  change ‖iteratedFDerivWithin ℝ k (prescribedParametricNode i) restartFourQInterval q‖ *
    ‖π‖ ^ k ≤ _
  simpa only [mul_one] using mul_le_mul huNorm hn (pow_nonneg (norm_nonneg _) _) (by
    exact mul_nonneg (by norm_num) (pow_nonneg (zpow_pos (by norm_num) _).le _))

theorem prescribedJointWeightDerivativesWithin
    (s : Set (ℝ × (Fin 8 → ℝ))) (hs : UniqueDiffOn ℝ s)
    (q : ℝ) (w : Fin 8 → ℝ) (hx : (q, w) ∈ s) (hw : ‖w‖ ≤ 2) (i : Fin 8) :
    ContDiffOn ℝ 5 (fun z : ℝ × (Fin 8 → ℝ) ↦ z.2 i) s ∧
    ∀ k ≤ 5, ‖iteratedFDerivWithin ℝ k (fun z : ℝ × (Fin 8 → ℝ) ↦ z.2 i) s (q, w)‖ ≤
      2 * (1 : ℝ) ^ k := by
  let L : (ℝ × (Fin 8 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro x
    change ‖x.2 i‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
  refine ⟨L.contDiff.contDiffOn, ?_⟩
  intro k hk
  change ‖iteratedFDerivWithin ℝ k L s (q, w)‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs L.contDiff.contDiffAt hx]
  simp only [one_pow, mul_one]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (norm_le_pi_norm w i).trans hw
  | succ k =>
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_one, L.fderiv]
      exact hL.trans (by norm_num)
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hd : fderiv ℝ (fun t ↦ L t) = fun _ ↦ L := funext fun _ ↦ L.fderiv
      rw [hd, iteratedFDeriv_succ_const]
      norm_num

theorem prescribedJointMomentContDiffAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (r : ℕ) : ContDiffAt ℝ 5 (prescribedJointMoment r) (q, w) := by
  let z := (q, w)
  let f (i : Fin 8) (t : ℝ × (Fin 8 → ℝ)) := t.2 i * prescribedParametricNode i t.1 ^ r
  have fAt (i : Fin 8) : ContDiffAt ℝ 5 (f i) z := by
    have hγ : ContDiffAt ℝ 5 (fun t : ℝ × (Fin 8 → ℝ) ↦ prescribedParametricNode i t.1) z :=
      (prescribedSpectralDerivativeBounds q hq i).2.1.contDiffAt.comp z contDiff_fst.contDiffAt
    have hl : ContDiffAt ℝ 5 (fun t : ℝ × (Fin 8 → ℝ) ↦ t.2 i) z := by
      let L : (ℝ × (Fin 8 → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))
      exact L.contDiff.contDiffAt
    exact hl.mul (hγ.pow r)
  have hfSum (u : Finset (Fin 8)) : ContDiffAt ℝ 5 (fun t ↦ ∑ i ∈ u, f i t) z := by
    classical
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffAt_const : ContDiffAt ℝ 5 (fun _ ↦ (0 : ℝ)) z)
    | @insert i u hi hrec =>
      simpa only [Finset.sum_insert hi, Pi.add_apply] using (fAt i).add hrec
  exact hfSum Finset.univ

theorem prescribedJointMomentDerivativeBounds : PrescribedJointMomentDerivativeBounds := by
  intro q hq w hw r hr k hk
  let s := restartFourQInterval ×ˢ (Set.univ : Set (Fin 8 → ℝ))
  let z := (q, w)
  let D := supplementDyadic 120
  let f (i : Fin 8) (z : ℝ × (Fin 8 → ℝ)) := z.2 i * prescribedParametricNode i z.1 ^ r
  have hz : z ∈ s := ⟨hq, trivial⟩
  have hu : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  have hs : UniqueDiffOn ℝ s := hu.prod uniqueDiffOn_univ
  have hD₁ : 1 ≤ D := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (120 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have fWithin (i : Fin 8) : ContDiffOn ℝ 5 (f i) s :=
    (prescribedJointWeightDerivativesWithin s hs q w hz hw i).1.mul ((prescribedJointNodeDerivativesWithin i q w hq).1.pow r)

  have fbound (i : Fin 8) : ‖iteratedFDerivWithin ℝ k (f i) s z‖ ≤ supplementDyadic 679 := by
    have hleft := prescribedJointWeightDerivativesWithin s hs q w hz hw i
    have hright := prescribedJointNodeDerivativesWithin i q w hq
    have hpow := prescribedMomentWeightedPower _ hright.1 hs hz 16 D (by norm_num) hD hright.2 r
    have hh := prescribedWeightedDerivativeProduct _ _ _ s z 5 2 (16 ^ r) 1 (r * D)
      hleft.1 (hright.1.pow r) hs hz (by norm_num) (by positivity) (by norm_num)
      (by positivity) hleft.2 hpow k hk
    apply hh.trans
    have hrD : 1 + (r : ℝ) * D ≤ supplementDyadic 130 := by
      have hr₇ : (r : ℝ) ≤ 7 := by exact_mod_cast hr
      have h08 : 1 + (r : ℝ) * D ≤ 8 * D := by
        linarith only [hD₁, mul_le_mul_of_nonneg_right hr₇ hD]
      apply h08.trans
      have heq : 8 * D = supplementDyadic 123 := by
        dsimp only [D, supplementDyadic]
        rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
      rw [heq]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hC : (2 : ℝ) * 16 ^ r ≤ supplementDyadic 29 := by
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr)
        (by norm_num)).trans (by norm_num [supplementDyadic])
    have hp : (1 + (r : ℝ) * D) ^ k ≤ supplementDyadic 650 := by
      apply (pow_le_pow_left₀ (by positivity) hrD k).trans
      apply (pow_le_pow_right₀ (by norm_num [supplementDyadic]) hk).trans
      unfold supplementDyadic
      rw [← zpow_natCast, ← zpow_mul]
      exact le_rfl
    apply (mul_le_mul hC hp (by positivity) (zpow_pos (by norm_num) _).le).trans
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  have hsumAt := prescribedJointMomentContDiffAt q hq w r
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hsumAt.of_le (by exact_mod_cast hk)) hz]
  change ‖iteratedFDerivWithin ℝ k (fun x ↦ ∑ i, f i x) s z‖ < _
  rw [iteratedFDerivWithin_fun_sum_apply hs hz (fun i _ ↦ (fWithin i).of_le (by exact_mod_cast hk) z hz)]
  apply (norm_sum_le _ _).trans_lt
  apply (Finset.sum_le_sum (fun i _ ↦ fbound i)).trans_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hpow : 8 * supplementDyadic 679 = supplementDyadic 682 := by
    unfold supplementDyadic
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  rw [hpow]
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG