module

public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimitsStatement
public import RestartedCG.FiniteDualInterpolation

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 2000000 in
theorem finiteDualPointwiseCommonSubsequenceLimits.{u} : FiniteDualPointwiseCommonSubsequenceLimits.{u} := by
  intro ι _ J A d x w P K Pe Po H h S D hJA hd hx hh hHne hK hweights hDual hUpd hH hPe hPo hExt hProd φ hφ
  let W : Set (↥S → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hW : IsCompact W := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hParity : ∃ (χ : ℕ → ℕ) (b : ℕ), StrictMono χ ∧ b ≤ 1 ∧ ∀ n, φ (χ n) % 2 = b := by
    by_cases hEven : ∃ᶠ n in atTop, φ n % 2 = 0
    · obtain ⟨χ, hχ, hm⟩ := extraction_of_frequently_atTop hEven
      exact ⟨χ, 0, hχ, by decide, hm⟩
    · have hOdd : ∃ᶠ n in atTop, φ n % 2 = 1 :=
        ((not_frequently.mp hEven).mono fun n hn ↦ (Nat.mod_two_eq_zero_or_one (φ n)).resolve_left hn).frequently
      obtain ⟨χ, hχ, hm⟩ := extraction_of_frequently_atTop hOdd
      exact ⟨χ, 1, hχ, le_rfl, hm⟩
  obtain ⟨χ, b, hχ, hb, hpar⟩ := hParity
  let wS (n : ℕ) (i : ↥S) := w n i
  obtain ⟨uS, huW, τ, hτ, hu⟩ := hW.tendsto_subseq
    (x := wS ∘ φ ∘ χ) (fun n i _ ↦ hweights (φ (χ n)) i i.property)
  let u (i : ι) : ℝ := if hi : i ∈ S then uS ⟨i, hi⟩ else 0
  let ψ := χ ∘ τ
  let f := φ ∘ ψ
  have hψ : StrictMono ψ := hχ.comp hτ
  have hf : StrictMono f := hφ.comp hψ
  have hm (n : ℕ) : f n % 2 = b := hpar (τ n)
  have hu' (i : ι) (hi : i ∈ S) : Tendsto (fun n ↦ w (f n) i) atTop (𝓝 (u i)) := by
    have h := (continuous_apply (⟨i, hi⟩ : ↥S)).continuousAt.tendsto.comp hu
    simpa only [u, dif_pos hi, Function.comp_def, wS, f, ψ] using h
  have hu0 (i : ι) : 0 ≤ u i := by
    by_cases hi : i ∈ S
    · simpa only [u, dif_pos hi] using (huW (⟨i, hi⟩ : ↥S) (Set.mem_univ _)).1
    · simp only [u, dif_neg hi, le_rfl]
  have hz (i : ι) (hi : i ∈ A) : u i = 0 :=
    tendsto_nhds_unique (hu' i (Finset.mem_union_right _ hi))
      ((hExt i hi).comp hf.tendsto_atTop)
  let Pe' := if b = 0 then Pe else Po
  let Po' := if b = 0 then Po else Pe
  have hp : ∀ i ∈ J, Pe'.eval (x i) * Po'.eval (x i) = h := by
    intro i hi
    by_cases hz : b = 0
    · simpa only [Pe', Po', if_pos hz] using hProd i hi
    · simpa only [Pe', Po', if_neg hz, mul_comm] using hProd i hi
  let g (n : ℕ) := f n / 2
  have hIndex (n : ℕ) : f n = 2 * g n + b := by
    simpa only [g, hm] using (Nat.div_add_mod (f n) 2).symm
  have hg : StrictMono g := by
    intro m n hmn
    have h := hf hmn
    rw [hIndex m, hIndex n] at h
    omega
  have hPe' (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ (P (f n)).eval (x i)) atTop (𝓝 (Pe'.eval (x i))) := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simpa only [hIndex, add_zero, Pe', if_pos rfl, Function.comp_def] using
        (hPe i hi).comp hg.tendsto_atTop
    · obtain rfl : b = 1 := by omega
      simpa only [hIndex, Pe', if_neg (by decide : (1 : ℕ) ≠ 0), Function.comp_def] using
        (hPo i hi).comp hg.tendsto_atTop
  have hPo' (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ (P (f n + 1)).eval (x i)) atTop (𝓝 (Po'.eval (x i))) := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simpa only [hIndex, add_zero, Po', if_pos rfl, Function.comp_def] using
        (hPo i hi).comp hg.tendsto_atTop
    · obtain rfl : b = 1 := by omega
      have he (n : ℕ) : f n + 1 = 2 * (g n + 1) := by rw [hIndex]; omega
      have hNext : StrictMono (fun n ↦ g n + 1) := fun _ _ hmn ↦ Nat.succ_lt_succ (hg hmn)
      simpa only [he, Po', if_neg (by decide : (1 : ℕ) ≠ 0), Function.comp_def] using
        (hPe i hi).comp hNext.tendsto_atTop
  have hf' : StrictMono (fun n ↦ f n + 1) := fun _ _ hmn ↦ Nat.succ_lt_succ (hf hmn)
  obtain ⟨R, hR, hCoeff, hCoeff', hRec⟩ :=
    finiteDualInterpolationTransport J A d x u (w ∘ f) (fun n ↦ w (f n + 1))
      (P ∘ f) (fun n ↦ P (f n + 1)) (K ∘ f) (fun n ↦ K (f n + 1))
      Pe' Po' (H ∘ f) (fun n ↦ H (f n + 1)) h hJA hd hx hh
      (fun n ↦ ⟨hHne _, hHne _⟩) (fun n ↦ ⟨hK _, hK _⟩)
      (fun n ↦ hDual (f n)) (fun n ↦ hDual (f n + 1)) (fun n ↦ hUpd (f n))
      (hH.comp hf.tendsto_atTop) (hH.comp hf'.tendsto_atTop)
      hu' hPe' hPo' hz hp
  exact ⟨ψ, u, R, b, hψ, hb, hm, hu', hu0, hR, hCoeff, hCoeff', hRec⟩

end RestartedCG
