module

public import RestartedCG.FiveNodeUniformLogSignStatement
public import RestartedCG.FiveNodeVariational
public import RestartedCG.FiveNodeRatioLimit
public import RestartedCG.FiveNodeTestInterval

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace ForsytheCG

theorem fiveNodeUniformLogSign : FiveNodeUniformLogSign := by
  classical
  intro X J U P K ν H Q h d N D DX hd hh hHlim hH hP hK hν hOrth hDual hTrans hU hTail hQlim hSub
  intro n hn z hz
  obtain ⟨hzX, hQz, hSign⟩ := hU z hz
  have hDz : D.eval z ≠ 0 := fun he ↦ by rw [he, mul_zero] at hSign; exact (lt_irrefl 0) hSign
  have hDXz : DX.eval z ≠ 0 := fun he ↦ by rw [he, zero_mul] at hSign; exact (lt_irrefl 0) hSign
  let R (k : ℕ) := fiveNodeReturnRatio P K H k z
  have hk (k : ℕ) (hkN : N ≤ k) : 0 < (K k).eval z := by
    rw [(hK k).2.1.eval_eq_prod_roots_of_monic (hK k).1.monic]
    apply Multiset.prod_pos
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    have hx' : (K k).IsRoot x := (mem_roots (hK k).1.monic.ne_zero).1 hx
    exact sub_pos.mpr ((hTail k hkN z hz).2 x hx')
  have hdeg (k : ℕ) : (K k).natDegree = d := (hK k).1.natDegree_eq
  have hRpos (k : ℕ) (hkN : N ≤ k) : 0 < R k := by
    change 0 < (P k).eval z * (P (k+1)).eval z * (K k).eval z / (H (k+1) * (K (k+1)).eval z)
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg (hTail k hkN z hz).1
      (hTail (k+1) (by omega) z hz).1) (hk k hkN)) (mul_pos (hH _) (hk (k+1) (by omega)))
  have hM (k : ℕ) (hkN : N ≤ k) :
      fiveNodeEnergy X (ν k) z (normalizedDualAt (K k) z) =
        (P k).eval z / (H k * DX.eval z * (K k).eval z) :=
    fiveNodeEnergyNodal X (ν k) (K k) (P k) z (H k) (by rwa [hdeg k]) (hP k)
      (fun p hp ↦ hOrth k p (by rwa [hdeg k] at hp)) hzX (hk k hkN).ne' (hH k).ne' (hDual k)
  have hComparison (k : ℕ) (hkN : N ≤ k) :
      (0 < D.eval z → R k ≤ R (k+1)) ∧ (D.eval z < 0 → R (k+1) ≤ R k) := by
    have hk₁ := hk (k+1) (by omega)
    have hk₂ := hk (k+2) (by omega)
    let S := (K (k+2)).roots.toFinset
    have hS : S.card = d := by
      rw [Multiset.toFinset_card_of_nodup (hK (k+2)).2.2, ← (hK (k+2)).2.1.natDegree_eq_card_roots, hdeg]
    have hSr (a : ℝ) (ha : a ∈ S) : (K (k+2)).IsRoot a :=
      (mem_roots (hK (k+2)).1.monic.ne_zero).1 (Multiset.mem_toFinset.1 ha)
    have hMin := fiveNodeEnergyMinimum X S (ν (k+2)) (K (k+2)) z (hν _)
      (Finset.card_pos.mp (hS.symm ▸ hd)) (hK (k+2)).1.monic ((hdeg _).trans hS.symm)
      hSr (fun p hp ↦ hOrth _ p (hS ▸ hp)) hzX hk₂.ne' (fun a ha ↦
        ((hTail (k+2) (by omega) z hz).2 a (hSr a ha)).le)
    have hTrialDegree : (normalizedDualAt (K (k+1)) z).natDegree ≤ S.card := by
      rw [hS]
      exact (natDegree_C_mul_le _ _).trans (hdeg _).le
    have hTrialEval : (normalizedDualAt (K (k+1)) z).eval z = 1 := by
      simp only [normalizedDualAt, eval_mul, eval_C, inv_mul_cancel₀ hk₁.ne']
    have hTrial := hMin.2.2 _ hTrialDegree hTrialEval
    rw [fiveNodeEnergyTransport X (ν k) (ν (k+2)) (K k) (K (k+1)) z (H k) (H (k+1))
      (hk k hkN).ne' hk₁.ne' (hH _).ne' (hTrans k)] at hTrial
    let C := H k * (K k).eval z ^ 2 / (H (k+1) * (K (k+1)).eval z ^ 2)
    let m₀ := (P k).eval z / (H k * DX.eval z * (K k).eval z)
    let m₂ := (P (k+2)).eval z / (H (k+2) * DX.eval z * (K (k+2)).eval z)
    have hC : 0 < C := div_pos (mul_pos (hH k) (pow_pos (hk k hkN) 2))
      (mul_pos (hH _) (pow_pos hk₁ 2))
    rw [hM k hkN, hM (k+2) (by omega)] at hTrial
    have hRatio : R (k+1) / R k = m₂ / (C * m₀) :=
      fiveNodeRatioIdentity _ _ _ _ _ _ _ _ _ _ (hTail k hkN z hz).1.ne
        (hTail (k+1) (by omega) z hz).1.ne (hk k hkN).ne' hk₁.ne' hk₂.ne'
        (hH _).ne' (hH _).ne' (hH _).ne' hDXz
    have hmon := fiveNodeRatioMonotone (R k) (R (k+1)) m₀ m₂ C (hRpos k hkN) hC hTrial hRatio
    refine ⟨fun hp ↦ hmon.1 ?_, fun hn ↦ hmon.2 ?_⟩
    · have hDpos : 0 < DX.eval z := pos_of_mul_pos_left hSign hp.le
      exact div_neg_of_neg_of_pos (hTail k hkN z hz).1 (mul_pos (mul_pos (hH _) hDpos) (hk k hkN))
    · have hDneg : DX.eval z < 0 := neg_of_mul_pos_left hSign hn.le
      exact div_pos_of_neg_of_neg (hTail k hkN z hz).1
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hH _) hDneg) (hk k hkN))
  have hShift : Tendsto (fun k : ℕ ↦ H (k+1)) atTop (𝓝 h) := hHlim.comp (tendsto_add_atTop_nat 1)
  have hRlim : Tendsto R atTop (𝓝 (Q.eval z / h)) := by
    apply fiveNodeRatioLimit (fun k ↦ (P k).eval z * (P (k+1)).eval z) (fun k ↦ H (k+1))
      (fun k ↦ (K k).eval z) (fun k ↦ (K (k+1)).eval z) (Q.eval z) h hh.ne' (hQlim z hz) hShift
    intro φ hφ
    obtain ⟨ψ, Kb, hψ, hKbdeg, hKbnonzero, hCoeffs, hNext⟩ := hSub φ hφ
    exact ⟨ψ, Kb.eval z, hψ, hKbnonzero z hz,
      RestartedCG.tendsto_eval_of_tendsto_coefficient d _ _ _ z (fun k ↦ (hdeg _).le) hKbdeg hCoeffs tendsto_const_nhds,
      RestartedCG.tendsto_eval_of_tendsto_coefficient d _ _ _ z (fun k ↦ (hdeg _).le) hKbdeg hNext tendsto_const_nhds⟩
  rcases lt_or_gt_of_ne hDz with hDn | hDp
  · have hLower : Q.eval z / h ≤ R n := le_of_tendsto hRlim (eventually_atTop.mpr ⟨n, fun k hkN ↦ by
      induction k, hkN using Nat.le_induction with
      | base => rfl
      | succ k hkn ih => exact ((hComparison k (hn.trans hkn)).2 hDn).trans ih⟩)
    have hArg : 1 ≤ h * R n / Q.eval z := (le_div_iff₀ hQz).2 (by
      have he := (div_le_iff₀ hh).1 hLower; simpa [mul_comm] using he)
    exact div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hArg) hDn.le
  · have hUpper : R n ≤ Q.eval z / h := ge_of_tendsto hRlim (eventually_atTop.mpr ⟨n, fun k hkN ↦ by
      induction k, hkN using Nat.le_induction with
      | base => rfl
      | succ k hkn ih => exact ih.trans ((hComparison k (hn.trans hkn)).1 hDp)⟩)
    have hArg : h * R n / Q.eval z ≤ 1 := (div_le_iff₀ hQz).2 (by
      have he := (le_div_iff₀ hh).1 hUpper; simpa only [one_mul, mul_comm h] using he)
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg (mul_nonneg hh.le (hRpos n hn).le) hQz.le) hArg) hDp.le

end ForsytheCG
