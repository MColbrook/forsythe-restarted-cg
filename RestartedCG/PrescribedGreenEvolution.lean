module

public import RestartedCG.PrescribedGreenEvolutionStatement

@[expose] public section


namespace ForsytheCG

open Filter
open scoped Topology

theorem prescribedGreenEvolution : PrescribedGreenEvolution := by
  intro E _ _ _ A st cu S U f x hSplit hComm hStable hBackward hs₀ hu₀ hs huL huR hSum hEnd
  let a (n : ℕ) : E := ∑ k ∈ Finset.range n, st n (k + 1) (f k (x k))
  let b (n : ℕ) (j : ℕ) : E := cu n (n + j + 1) (f (n + j) (x (n + j)))
  let c (n : ℕ) : E := ∑' j, b n j
  have ha (n : ℕ) : a (n + 1) = A n (a n) + S (f n (x n)) := by
    rw [show a (n + 1) = _ from Finset.sum_range_succ _ _, hs₀]
    rw [show A n (a n) = ∑ k ∈ Finset.range n, A n (st n (k + 1) (f k (x k))) from map_sum _ _ _]
    congr 1
    exact Finset.sum_congr rfl (fun k hk ↦ hs n (k + 1) (by simpa using Finset.mem_range.mp hk) _)
  have hc (n : ℕ) : A n (c n) = U (f n (x n)) + c (n + 1) := by
    rw [show A n (c n) = ∑' j, A n (b n j) from (A n).map_tsum (hSum n),
      ((A n).summable (hSum n)).tsum_eq_zero_add]
    dsimp only [b, c]
    simp only [add_zero]
    rw [huL n (n + 1) (Nat.lt_succ_self _), hu₀]
    congr 1
    apply tsum_congr
    intro j
    have he : n + (j + 1) = n + 1 + j := by omega
    rw [he, huL n (n + 1 + j + 1) (by omega)]
  change (∀ n, x n = a n - c n) ↔ _
  constructor
  · intro hFixed
    refine ⟨fun n ↦ ?_, ?_⟩
    · have hAx : A n (x n) = A n (a n) - (U (f n (x n)) + c (n + 1)) := by
        rw [← hc n, ← map_sub, ← hFixed n]
      rw [hFixed (n + 1), ha, hAx]
      calc
        _ = (A n (a n) - (U (f n (x n)) + c (n + 1))) +
            (S (f n (x n)) + U (f n (x n))) := by abel
        _ = _ := by rw [hSplit]
    · rw [hFixed 0, map_sub]
      have ha₀ : a 0 = 0 := by simp [a]
      rw [ha₀, map_zero, show S (c 0) = 0 by
        rw [show S (c 0) = ∑' j, S (b 0 j) from S.map_tsum (hSum 0)]
        simp [b, hBackward], sub_zero]
  · rintro ⟨hStep, hInit⟩
    have hSt (n : ℕ) : S (x n) = a n := by
      induction n with
      | zero => simpa [a] using hInit
      | succ n ih => rw [hStep n, map_add, hComm, ih, ha]
    have hCu (n : ℕ) : U (x n) = -c n := by
      let w (m : ℕ) : E := cu n (n + m) (x (n + m))
      have hw (m : ℕ) : w m = U (x n) + ∑ j ∈ Finset.range m, b n j := by
        induction m with
        | zero => simpa [w] using hu₀ n (x n)
        | succ m ih =>
          rw [show w (m + 1) = cu n (n + m + 1) (x (n + m + 1)) by simp [w, Nat.add_assoc],
            hStep (n + m), map_add, huR n (n + m) (by omega)]
          change w m + b n m = _
          rw [ih, Finset.sum_range_succ, add_assoc]
      have hLimit : Tendsto w atTop (𝓝 (U (x n) + c n)) := by
        have hFun : w = (fun m ↦ U (x n) + ∑ j ∈ Finset.range m, b n j) := funext hw
        rw [hFun]
        exact tendsto_const_nhds.add (hSum n).hasSum.tendsto_sum_nat
      exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique hLimit (hEnd n))
    intro n
    rw [← hSplit (x n), hSt n, hCu n, sub_eq_add_neg]

theorem prescribedGreenBoundaryDecay : PrescribedGreenBoundaryDecay := by
  intro E _ _ N K cu x hN hProduct hWeighted n
  let C : ℝ := K * (((N + n : ℕ) : ℝ) ^ (1/4 : ℝ))⁻¹
  let m (j : ℕ) : ℝ := ((N + (n + j) : ℕ) : ℝ)
  have hNn : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + n by omega)
  have hm (j : ℕ) : 0 < m j := by
    dsimp only [m]
    exact_mod_cast (show 0 < N + (n + j) by omega)
  have hmInf : Tendsto m atTop atTop := by
    show Tendsto (fun j : ℕ ↦ ((N + (n + j) : ℕ) : ℝ)) atTop atTop
    exact tendsto_natCast_atTop_atTop.comp (by
      simpa only [← Nat.add_assoc, Nat.add_comm (N + n)] using tendsto_add_atTop_nat (N + n))
  have hMajor : Tendsto (fun j ↦ C * (m j) ^ (-(1/4) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hmInf).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun j ↦ norm_nonneg _) _ hMajor
  intro j
  have hCoef : 0 ≤ K * (m j / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ) :=
    (norm_nonneg _).trans (hProduct n j)
  calc
    _ ≤ ‖cu n (n + j)‖ * ‖x (n + j)‖ := (cu n (n + j)).le_opNorm _
    _ ≤ (K * (m j / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) * (Real.sqrt (m j))⁻¹ :=
      mul_le_mul (hProduct n j) (hWeighted (n + j)) (norm_nonneg _) hCoef
    _ = C * (m j) ^ (-(1/4) : ℝ) := by
      rw [Real.div_rpow (hm j).le hNn.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (hm j).le]
      dsimp only [C]
      rw [show (-(1/4) : ℝ) = 1/4 + -(1/2) by norm_num,
        Real.rpow_add (hm j)]
      ring

end ForsytheCG
