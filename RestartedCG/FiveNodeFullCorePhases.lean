module

public import RestartedCG.FiveNodeFullCorePhasesStatement
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimits

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 2500000 in
theorem fiveNodeFullCorePhases : FiveNodeFullCorePhases := by
  classical
  intro J A w P K Pe Po H h S DX hJA hJ hh hH hHlim hK hw hPrimal hRec hUpd hPe hPo hExt hProd φ v hφ hv
  obtain ⟨ψ, u, R, b, hψ, hb, hParity, hu, hu0, hR, hKlim, hKlim', hDual⟩ :=
    finiteDualPointwiseCommonSubsequenceLimits J A 1 id w P K Pe Po H h hJA (by omega)
      (fun _ _ _ _ h ↦ h) hh (fun n ↦ (hH n).ne') hK
      (fun n x hx ↦ ⟨(hw n x hx).1.le, (hw n x hx).2⟩) hRec hUpd hHlim hPe hPo hExt hProd φ hφ
  let f := φ ∘ ψ
  let k (n : ℕ) := f n / 2
  have hf : StrictMono f := hφ.comp hψ
  have hfSucc : StrictMono (fun n ↦ f n + 1) := fun _ _ h ↦ Nat.succ_lt_succ (hf h)
  have hSplit (n : ℕ) : f n = 2 * k n + b := by
    simpa only [k, show f n % 2 = b from hParity n] using (Nat.div_add_mod (f n) 2).symm
  have hk : StrictMono k := by
    intro m n hmn
    have h := hf hmn
    rw [hSplit m, hSplit n] at h
    omega
  have hPos (x : ℝ) (hx : x ∈ J) : 0 < u x := by
    have h := tendsto_nhds_unique (hu x (Finset.mem_union_left A hx))
      (((hv x hx).1).comp hψ.tendsto_atTop)
    simpa only [h] using (hv x hx).2
  have hZero (x : ℝ) (hx : x ∈ A) : u x = 0 :=
    tendsto_nhds_unique (hu x (Finset.mem_union_right J hx)) ((hExt x hx).comp hf.tendsto_atTop)
  let F := if b = 0 then Pe else Po
  let G := if b = 0 then Po else Pe
  let u' (x : ℝ) := u x * (F.eval x) ^ 2 / h
  have hFne (x : ℝ) (hx : x ∈ J) : F.eval x ≠ 0 := by
    have hn : Pe.eval x * Po.eval x ≠ 0 := by rw [hProd x hx]; exact hh.ne'
    by_cases hb : b = 0
    · exact fun h ↦ hn (by rw [show Pe.eval x = 0 from (if_pos hb : F = Pe) ▸ h, zero_mul])
    · exact fun h ↦ hn (by rw [show Po.eval x = 0 from (if_neg hb : F = Po) ▸ h, mul_zero])
  have hPos' (x : ℝ) (hx : x ∈ J) : 0 < u' x :=
    div_pos (mul_pos (hPos x hx) (sq_pos_of_ne_zero (hFne x hx))) hh
  have hZero' (x : ℝ) (hx : x ∈ A) : u' x = 0 := by
    simp only [u', hZero x hx, zero_mul, zero_div]
  have hF (x : ℝ) (hx : x ∈ S) :
      Tendsto (fun n ↦ (P (f n)).eval x) atTop (𝓝 (F.eval x)) := by
    by_cases hb : b = 0
    · simpa only [hSplit, hb, add_zero, F, if_true, Function.comp_def] using
        (hPe x hx).comp hk.tendsto_atTop
    · have h₁ : b = 1 := by omega
      simpa only [hSplit, h₁, F, if_neg (by decide : (1 : ℕ) ≠ 0), Function.comp_def] using
        (hPo x hx).comp hk.tendsto_atTop
  have hG (x : ℝ) (hx : x ∈ S) :
      Tendsto (fun n ↦ (P (f n + 1)).eval x) atTop (𝓝 (G.eval x)) := by
    by_cases hb : b = 0
    · simpa only [hSplit, hb, add_zero, G, if_true, Function.comp_def] using
        (hPo x hx).comp hk.tendsto_atTop
    · have he (n : ℕ) : f n + 1 = 2 * (k n + 1) := by rw [hSplit]; omega
      have hk' : StrictMono (fun n ↦ k n + 1) := fun _ _ h ↦ Nat.succ_lt_succ (hk h)
      simp only [he, G, if_neg hb]
      exact (hPe x hx).comp hk'.tendsto_atTop
  have hu' (x : ℝ) (hx : x ∈ S) :
      Tendsto (fun n ↦ w (f n + 1) x) atTop (𝓝 (u' x)) := by
    have h := ((hu x hx).mul ((hF x hx).pow 2)).div (hHlim.comp hf.tendsto_atTop) hh.ne'
    change Tendsto (fun n ↦ w (f n) x * (P (f n)).eval x ^ 2 / H (f n)) atTop (𝓝 (u' x)) at h
    simpa only [← fun n ↦ hUpd (f n) x hx] using h
  have hMoment (i : ℕ → ℕ) (z : ℝ → ℝ) (T : ℝ[X])
      (hv : ∀ x ∈ S, Tendsto (fun n ↦ w (i n) x) atTop (𝓝 (z x)))
      (ht : ∀ x ∈ S, Tendsto (fun n ↦ (P (i n)).eval x) atTop (𝓝 (T.eval x)))
      (hZ : ∀ x ∈ A, z x = 0) (q : ℝ[X]) (hq : q.natDegree < 3) :
      (∑ x ∈ J, z x * (T * q).eval x) = 0 := by
    have hSum : Tendsto (fun n ↦ ∑ x ∈ S, w (i n) x * (P (i n) * q).eval x) atTop
        (𝓝 (∑ x ∈ S, z x * (T * q).eval x)) := by
      simp only [eval_mul]
      exact tendsto_finsetSum _ fun x hx ↦ (hv x hx).mul ((ht x hx).mul_const _)
    have hConstant : Tendsto (fun n ↦ ∑ x ∈ S, w (i n) x * (P (i n) * q).eval x) atTop (𝓝 0) := by
      simp only [fun n ↦ hPrimal (i n) q hq, tendsto_const_nhds]
    have hSum0 := tendsto_nhds_unique hSum hConstant
    have hA : (∑ x ∈ A, z x * (T * q).eval x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hZ x hx, zero_mul]
    change (∑ x ∈ J ∪ A, z x * (T * q).eval x) = 0 at hSum0
    rwa [Finset.sum_union hJA, hA, add_zero] at hSum0
  have hMF := hMoment f u F hu hF hZero
  have hMG := hMoment (fun n ↦ f n + 1) u' G hu' hG hZero'
  by_cases hb : b = 0
  · refine ⟨u, u', fun x hx ↦ ⟨hPos x hx, hPos' x hx⟩, ?_, ?_⟩
    · simpa only [F, hb, if_true] using hMF
    · simpa only [G, hb, if_true] using hMG
  · refine ⟨u', u, fun x hx ↦ ⟨hPos' x hx, hPos x hx⟩, ?_, ?_⟩
    · simpa only [G, if_neg hb] using hMG
    · simpa only [F, if_neg hb] using hMF

end RestartedCG
