module

public import RestartedCG.PeriodicEulerBlockEstimatesStatement
public import RestartedCG.PeriodicEulerStepEstimates
public import RestartedCG.DiscreteTubeGronwall

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem periodicEulerBlockEstimates : PeriodicEulerBlockEstimates := by
  intro E _ _ U G γ r M hU hM tube F V h n φ H R C B J hH hR hR1 hC hB hJ
    hh hClock hV0 hV hVstep hF x a ha hx dmax hRadius
  let τ := eulerBlockTime h
  let Z (i : ℕ) := indexedComposition F 0 i x
  let d (i : ℕ) := ‖Z i - γ (φ + τ i)‖
  let stateRate := (C + M ^ 2) * R
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hτ (i : ℕ) : τ (i + 1) = τ i + h i := Finset.sum_range_succ h i
  have hτIcc (i : ℕ) (hi : i ≤ n) : τ i ∈ Set.Icc (0 : ℝ) H := by
    constructor
    · exact Finset.sum_nonneg fun j hj ↦ (hh j ((Finset.mem_range.1 hj).trans_le hi)).1
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun j hj _ ↦ (hh j (Finset.mem_range.1 hj)).1)).trans hClock
  have hZ (i : ℕ) : Z (i + 1) = F i (Z i) := by
    simp only [Z, indexedComposition, zero_add, Function.comp_apply]
  have h0 : d 0 ≤ a := by simpa [d, Z, τ, eulerBlockTime, indexedComposition] using hx
  have hw (i : ℕ) (hi : i < n) (hd : d i ≤ r) :
      d (i + 1) ≤ (1 + M * h i) * d i + stateRate * h i := by
    have hz : Z i ∈ Metric.closedBall (γ (φ + τ i)) r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hd
    obtain ⟨hv, hvd⟩ := (hF i hi).2 (Z i) hz
    have hs := (periodicEulerStepEstimates E U G γ r M tube (F i) (Z i) (φ + τ i)
      (h i) C hz hC (hh i hi).1 ((hh i hi).2.trans hR1) hv hvd).1
    have hh2 : (h i) ^ 2 ≤ R * h i := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hh i hi).2 (hh i hi).1
    unfold d
    rw [hZ, hτ, ← add_assoc]
    refine hs.trans (add_le_add le_rfl ?_)
    change (C + M ^ 2) * h i ^ 2 ≤ stateRate * h i
    calc
      (C + M ^ 2) * h i ^ 2 ≤ (C + M ^ 2) * (R * h i) :=
        mul_le_mul_of_nonneg_left hh2 (add_nonneg hC (sq_nonneg M))
      _ = _ := by dsimp [stateRate]; ring
  have hTracking (i : ℕ) (hi : i ≤ n) : d i ≤ dmax ∧ d i ≤ r :=
    discreteTubeGronwall d h n a stateRate M H r ha
      (mul_nonneg (add_nonneg hC (sq_nonneg M)) hR) hM0 hH h0
      (fun j hj ↦ (hh j hj).1) hClock hRadius hw i hi
  have hTube (i : ℕ) (hi : i ≤ n) : Z i ∈ Metric.closedBall (γ (φ + τ i)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hTracking i hi).2
  have hIn (i : ℕ) (hi : i ≤ n) : Z i ∈ U := tube.ball_subset _ (hTube i hi)
  refine ⟨fun i hi ↦ ⟨hIn i hi, (hTracking i hi).1⟩, ?_⟩
  let D : ℕ → E →L[ℝ] E :=
    Nat.rec 1 (fun i next ↦ fderiv ℝ (F i) (Z i) * next)
  have hD0 : D 0 = 1 := rfl
  have hD (i : ℕ) : D (i + 1) = fderiv ℝ (F i) (Z i) * D i := rfl
  have hHas (i : ℕ) (hi : i ≤ n) : HasFDerivAt (indexedComposition F 0 i) (D i) x := by
    induction i with
    | zero => exact hasFDerivAt_id x
    | succ i ih =>
      have hin : i < n := hi
      have hAt : HasFDerivAt (F i) (fderiv ℝ (F i) (Z i)) (Z i) :=
        (((hF i hin).1.contDiffAt (hU.mem_nhds (hIn i hin.le))).differentiableAt
          (by norm_num)).hasFDerivAt
      rw [indexedComposition, zero_add, hD]
      exact hAt.comp x (ih hin.le)
  let q (i : ℕ) := ‖D i - V (τ i)‖
  let derivativeRate := M * B * dmax + (C * B + J) * R
  have hDx0 : q 0 ≤ 0 := by
    simp [q, hD0, τ, eulerBlockTime, hV0]
  have hdx (i : ℕ) (hi : i < n) :
      q (i + 1) ≤ (1 + (M + C) * h i) * q i + derivativeRate * h i := by
    obtain ⟨hv, hdv⟩ := (hF i hi).2 (Z i) (hTube i hi.le)
    obtain ⟨_, hNorm, hDiff⟩ := periodicEulerStepEstimates E U G γ r M tube (F i) (Z i)
        (φ + τ i) (h i) C (hTube i hi.le) hC (hh i hi).1 ((hh i hi).2.trans hR1) hv hdv
    let A := fderiv ℝ (F i) (Z i)
    let W : E →L[ℝ] E := 1 + h i • fderiv ℝ G (γ (φ + τ i))
    let v := V (τ i)
    let w := V (τ (i + 1))
    have hdif : ‖A - W‖ ≤ M * h i * d i + C * (h i) ^ 2 := hDiff
    have hvstep : ‖w - W * v‖ ≤ J * (h i) ^ 2 := hVstep i hi
    have hid : A * D i - w = (A * (D i - v) + (A - W) * v) - (w - W * v) := by
      noncomm_ring
    have hh0 := (hh i hi).1
    have hBound : ‖v‖ ≤ B := hV (τ i) (hτIcc i hi.le)
    have hterm : ‖(A - W) * v‖ ≤ (M * h i * d i + C * (h i) ^ 2) * B :=
      (norm_mul_le _ _).trans (mul_le_mul hdif hBound (norm_nonneg _)
        (add_nonneg (mul_nonneg (mul_nonneg hM0 hh0) (norm_nonneg _)) (mul_nonneg hC (sq_nonneg _))))
    have hFirst : ‖A * (D i - v)‖ ≤ (1 + (M + C) * h i) * q i :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
    have hdmax := (hTracking i hi.le).1
    have hh2 : (h i) ^ 2 ≤ R * h i := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hh i hi).2 hh0
    change ‖D (i + 1) - w‖ ≤ _
    rw [hD, hid]
    calc
      ‖(A * (D i - v) + (A - W) * v) - (w - W * v)‖ ≤
          (‖A * (D i - v)‖ + ‖(A - W) * v‖) + ‖w - W * v‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1 + (M + C) * h i) * q i + (M * h i * d i + C * (h i) ^ 2) * B +
          J * (h i) ^ 2 :=
        add_le_add (add_le_add hFirst hterm) hvstep
      _ ≤ _ := by
        dsimp only [derivativeRate]
        nlinarith only [mul_le_mul_of_nonneg_left hdmax
          (mul_nonneg (mul_nonneg hM0 hh0) hB),
          mul_le_mul_of_nonneg_left hh2 (add_nonneg (mul_nonneg hC hB) hJ)]
  have hDmax0 : 0 ≤ dmax :=
    mul_nonneg (add_nonneg ha (mul_nonneg (mul_nonneg (add_nonneg hC (sq_nonneg M)) hR) hH))
      (Real.exp_pos _).le
  have hRate0 : 0 ≤ derivativeRate := add_nonneg (mul_nonneg (mul_nonneg hM0 hB) hDmax0)
    (mul_nonneg (add_nonneg (mul_nonneg hC hB) hJ) hR)
  have hFinal := discreteTubeGronwall q h n 0 derivativeRate (M + C) H
    ((0 + derivativeRate * H) * Real.exp ((M + C) * H)) le_rfl hRate0
    (add_nonneg hM0 hC) hH hDx0 (fun i hi ↦ (hh i hi).1) hClock le_rfl
    (fun i hi _ ↦ hdx i hi) n le_rfl
  exact ⟨D n, hHas n le_rfl, by simpa only [zero_add] using hFinal.1⟩

end ForsytheCG
