module
public import RestartedCG.LogCancellation
public import RestartedCG.FiveNodeUniformLogSign

/-! # A logarithmic potential with one variational test point

The coefficients in the reciprocal interpolation usually have a sum
different from one. The positive sum multiplies the energy logarithm.
The Taylor estimate is the authors' `logIncrement_nonneg_of_momentCancellation`.
-/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [DecidableEq ι]

theorem weighted_log_exclusion (S : Finset ι) (g : ι) (hg : g∈S) (a : ι → ℝ)
    (H : ℕ → ℝ) (b v : ℕ → ι → ℝ) (h C : ℝ)
    (hap : a g = 1) (ha : 0 < ∑ i∈S, a i) (hh : 0 < h) (hC : 0 ≤ C)
    (hHp : ∀ k, 0 < H k) (hHl : ∀ k, H k ≤ h) (hH : Tendsto H atTop (𝓝 h))
    (hbnd : ∀ k i, i∈S → |v k i| ≤ C*(h-H k))
    (hzero : ∀ k, (∑ i∈S, a i*v k i)=0)
    (htest : ∀ᶠ k in atTop, ∑ i∈S, a i*(Real.log (1+v k i)+
      Real.log (h/H (k+1))+b k i-b (k+1) i) ≤ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hbg : Tendsto (fun k ↦ b (φ k) g) atTop atBot)
    (hbi : ∀ i∈S.erase g, ∃ t : ℝ, Tendsto (fun k ↦ b (φ k) i) atTop (𝓝 t)) : False := by
  classical
  let L := ∑ i∈S, a i
  let B := L/2
  let T := ∑ i∈S, |a i|
  let U := fun k ↦ ∑ i∈S, a i*b k i
  let Φ := fun k ↦ L*Real.log (H k)+U k
  have hB : 0 < B := half_pos ha
  have δ : Tendsto (fun k ↦ h-H k) atTop (𝓝 0) := by
    simpa only [sub_self] using hH.const_sub h
  have hsmall : ∀ᶠ k in atTop, C*(h-H k) ≤ 1/2 := by
    have ht := δ.const_mul C; rw [mul_zero] at ht
    exact ht.eventually_le_const (by norm_num)
  have hquad : ∀ᶠ k in atTop, T*(2*C^2*(h-H k)) ≤ B/h := by
    have ht := (δ.const_mul (2*C^2)).const_mul T
    simp only [mul_zero] at ht
    exact ht.eventually_le_const (div_pos hB hh)
  have hmono : ∀ᶠ k in atTop, Φ k ≤ Φ (k+1) := by
    filter_upwards [htest,hsmall,hquad] with k hk hs hq
    have hpos := logIncrement_nonneg_of_momentCancellation S a (v k) (h-H k) C h B (H k)
      (sub_nonneg.mpr (hHl k)) hC hh hB (hHp k) (by linarith [hHl k]) hs (hbnd k)
      (by dsimp only [B,L]; ring) (hzero k) hq
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul] at hk hpos
    rw [Real.log_div hh.ne' (hHp (k+1)).ne'] at hk
    rw [Real.log_div hh.ne' (hHp k).ne'] at hpos
    dsimp only [Φ,U,L]
    linarith only [hk,hpos]
  choose t ht using fun i : ↥(S.erase g) ↦ hbi i i.property
  let t' := fun i ↦ if q : i∈S.erase g then t ⟨i,q⟩ else 0
  have hrest := tendsto_finsetSum (S.erase g) fun i hi ↦
    (show Tendsto (fun k ↦ b (φ k) i) atTop (𝓝 (t' i)) from by
      rw [show t' i=t ⟨i,hi⟩ from dite_eq_left hi]
      exact ht ⟨i,hi⟩).const_mul (a i)
  have hbnd' := ((hH.comp hφ.tendsto_atTop).log hh.ne').const_mul L
  have hu := (hbnd'.add hrest).eventually_le_const (lt_add_one _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hmono
  have hlower (k) (hk : N ≤ k) : Φ N ≤ Φ k := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (hN k hk)
  let A := L*Real.log h + ∑ i∈S.erase g, a i*t' i
  have hglo := (tendsto_atBot.mp hbg) (Φ N-A-2)
  obtain ⟨k,hk,hu',hg'⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop N).and (hu.and hglo)).exists
  have hsplit := Finset.sum_erase_add S (fun i ↦ a i*b (φ k) i) hg
  rw [hap,one_mul] at hsplit
  change L*Real.log (H (φ k))+(∑ i∈S.erase g, a i*b (φ k) i) ≤ A+1 at hu'
  change b (φ k) g ≤ Φ N-A-2 at hg'
  have hs := hlower _ hk
  change Φ N ≤ L*Real.log (H (φ k))+(∑ i∈S, a i*b (φ k) i) at hs
  linarith only [hs,hu',hg',hsplit]

end ForsytheKrylov.Hermitian
