module

public import RestartedCG.QuarticExampleWeightedRemainderStatement
public import RestartedCG.QuarticExampleTimeCoefficientBounds

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

private noncomputable def rowMask (keep : Fin 7 → Bool) :
    PrescribedRawResult →L[ℝ] (Fin 7 → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ if keep i then
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ)) else 0)

private theorem rowMask_norm (b : Fin 7 → Bool) : ‖rowMask b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  change ‖(if b i then
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ)) else 0) x‖ ≤ ‖x‖
  split
  · change ‖x.2 i‖ ≤ ‖x‖
    exact (norm_le_pi_norm x.2 i).trans (by simp [Prod.norm_def])
  · simp

private structure FirstJet {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) (K : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  val : ‖f x‖ ≤ K
  deriv : ‖fderiv ℝ f x‖ ≤ K

private theorem FirstJet.add {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X} {K L : ℝ}
    (hf : FirstJet f x K) (hg : FirstJet g x L) :
    FirstJet (fun y ↦ f y + g y) x (K + L) := by
  have h := hf.diff.hasFDerivAt.add hg.diff.hasFDerivAt
  refine ⟨h.differentiableAt, (norm_add_le _ _).trans (add_le_add hf.val hg.val), ?_⟩
  change ‖fderiv ℝ (f + g) x‖ ≤ K + L
  rw [h.fderiv]
  exact (norm_add_le _ _).trans (add_le_add hf.deriv hg.deriv)

private theorem FirstJet.smul {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X} {K L : ℝ}
    (h : FirstJet f x K) {a : ℝ} (ha : ‖a‖ ≤ L) :
    FirstJet (fun y ↦ a • f y) x (L * K) := by
  have hh := h.diff.hasFDerivAt.const_smul a
  refine ⟨hh.differentiableAt, ?_, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul ha h.val (norm_nonneg _) ((norm_nonneg _).trans ha)
  · change ‖fderiv ℝ (a • f) x‖ ≤ L * K
    rw [hh.fderiv, norm_smul]
    exact mul_le_mul ha h.deriv (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem FirstJet.mask {f : PrescribedTimeState → PrescribedRawResult}
    {x : PrescribedTimeState} {K : ℝ} (h : FirstJet f x K) (b : Fin 7 → Bool) :
    FirstJet (rowMask b ∘ f) x K := by
  have hh := (rowMask b).hasFDerivAt.comp x h.diff.hasFDerivAt
  refine ⟨hh.differentiableAt, ?_, ?_⟩
  · exact (((rowMask b).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (rowMask_norm b))).trans h.val
  · rw [hh.fderiv]
    exact (((rowMask b).opNorm_comp_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (rowMask_norm b))).trans h.deriv

set_option maxHeartbeats 700000 in
/-- The bound before the final rounding in (S.4.8), used for conversion to the Euclidean norm. -/
theorem prescribedWeightedRemainderBoundsSharp :
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖z‖ ≤ prescribedTimeMagnitude → |t| ≤ supplementDyadic (-2000000) →
    let R := prescribedWeightedRemainder d t
    DifferentiableAt ℝ R (q, z) ∧
    ‖R (q, z)‖ < supplementDyadic 2950004 ∧
    ‖fderiv ℝ R (q, z)‖ < supplementDyadic 2950004 := by
  intro α c v qStar omega d hd q hq t z ha hz ht R
  let x : PrescribedTimeState := (q, z)
  let K := supplementDyadic 2950000
  have hP (n : ℕ) (hn : n ≤ 3) : FirstJet (prescribedTimeTaylorRemainder d n t) x K := by
    have h := (prescribedTimeTaylorRemainderBound α c v qStar omega hd q hq t z ha hz ht n hn).2
    exact ⟨h.1, h.2.1.le, h.2.2.le⟩
  have hC (n : ℕ) (hn : n ≤ 3) : FirstJet (prescribedTimeTaylorCoefficient d (n + 1)) x K := by
    have h := prescribedTimeTaylorCoefficientBounds α c v qStar omega hd q hq z ha hz n hn
    exact ⟨h.1, h.2.1.le, h.2.2.le⟩
  have hq₀ : |q| ≤ 4 := by
    apply abs_le.mpr
    unfold restartFourQInterval at hq
    constructor <;> linarith [hq.1, hq.2]
  have hB : prescribedTimeMagnitude ≤ K :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide)
  have h1 : (1 : ℝ) ≤ K := by
    change (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ (2950000 : ℤ)
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have h4 : (4 : ℝ) ≤ K := by
    have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    rw [h]
    exact zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hId : FirstJet id x K := by
    refine ⟨differentiableAt_id, ?_, ?_⟩
    · change ‖x‖ ≤ K
      exact max_le (by simpa only [Real.norm_eq_abs] using hq₀.trans h4) (hz.trans hB)
    · rw [fderiv_id]
      exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := PrescribedTimeState)).trans h1
  have ht₁ : |t| ≤ 1 := ht.trans (by
    change (2 : ℝ) ^ (-2000000 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ)
    exact zpow_le_zpow_right₀ (by norm_num) (by decide))
  have hb₁ : ‖(1 + t : ℝ)‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hb₂ : ‖(2 + t : ℝ)‖ ≤ 3 := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by norm_num; linarith)
  have hb₃ : ‖(1 + t : ℝ)^2‖ ≤ 4 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hb₁ 2).trans_eq (by norm_num)
  let A := fun i : Fin 7 ↦ decide (i = 0)
  let N := fun i : Fin 7 ↦ decide (1 ≤ i.val ∧ i.val ≤ 4)
  let E := fun i : Fin 7 ↦ decide (5 ≤ i.val)
  have hA : (rowMask A : PrescribedRawResult → Fin 7 → ℝ) = prescribedRemainderHead := by
    funext p i
    fin_cases i <;> rfl
  have hN : (rowMask N : PrescribedRawResult → Fin 7 → ℝ) = prescribedRemainderCore := by
    funext p i
    fin_cases i <;> rfl
  have hE : (rowMask E : PrescribedRawResult → Fin 7 → ℝ) = prescribedRemainderExterior := by
    funext p i
    fin_cases i <;> rfl
  have h := ((((((hP 1 (by decide)).mask A).add ((hC 1 (by decide)).mask N)).add
    (((hP 2 (by decide)).mask N).smul hb₁)).add (hId.mask E)).add
    (((hC 2 (by decide)).mask E).smul hb₂)).add (((hP 3 (by decide)).mask E).smul hb₃)
  rw [hA, hN, hE] at h
  have hJet : FirstJet R x (K + K + 2 * K + K + 3 * K + 4 * K) := h
  have hK : 0 < K := zpow_pos (by norm_num) _
  have hstrict : K + K + 2 * K + K + 3 * K + 4 * K < supplementDyadic 2950004 := by
    calc
      _ = 12 * K := by ring
      _ < 16 * K := mul_lt_mul_of_pos_right (by norm_num) hK
      _ = supplementDyadic 2950004 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num]
        change (2 : ℝ) ^ (4 : ℤ) * (2 : ℝ) ^ (2950000 : ℤ) = _
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
  exact ⟨hJet.diff, hJet.val.trans_lt hstrict, hJet.deriv.trans_lt hstrict⟩

theorem prescribedWeightedRemainderBounds : PrescribedWeightedRemainderBounds := by
  intro α c v qStar omega d hd q hq t z ha hz ht
  obtain ⟨hR,hval,hderiv⟩ := prescribedWeightedRemainderBoundsSharp α c v qStar omega hd q hq t z ha hz ht
  have h : supplementDyadic 2950004 ≤ supplementDyadic 3000000 :=
    zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by decide)
  exact ⟨hR,hval.trans_le h,hderiv.trans_le h⟩

end ForsytheCG
