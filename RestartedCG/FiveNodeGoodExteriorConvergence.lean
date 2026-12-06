module

public import RestartedCG.FiveNodeGoodExteriorConvergenceStatement
public import RestartedCG.FiveNodeExtremeGapSelection
public import RestartedCG.FiveNodeCommonCoreGeometry
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimits
public import RestartedCG.DualExtremeLimitOnTail
public import RestartedCG.DualRootIsolation

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

private theorem eventually_of_both_parities
    (f : ℕ → Prop) (hE : ∀ᶠ n in atTop, f (2 * n)) (hO : ∀ᶠ n in atTop, f (2 * n + 1)) :
    ∀ᶠ n in atTop, f n := by
  obtain ⟨Nₑ, hₑ⟩ := eventually_atTop.mp hE
  obtain ⟨Nₒ, hₒ⟩ := eventually_atTop.mp hO
  refine eventually_atTop.mpr ⟨2 * max Nₑ Nₒ, fun n hn ↦ ?_⟩
  let k := n / 2
  have hIndex : n = 2 * k + n % 2 := (Nat.div_add_mod n 2).symm
  have he : Nₑ ≤ max Nₑ Nₒ := le_max_left _ _
  have ho : Nₒ ≤ max Nₑ Nₒ := le_max_right _ _
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hm, add_zero] at hIndex
    rw [hIndex]
    exact hₑ k (by omega)
  · rw [hm] at hIndex
    rw [hIndex]
    exact hₒ k (by omega)

set_option maxHeartbeats 4000000 in
theorem fiveNodeGoodExteriorConvergence : FiveNodeGoodExteriorConvergence := by
  classical
  intro J A l r h exteriorRight Pe Po P K w ν H S D DX d hJA hJ hl hr hlr hGap hSide hh hH hHlim
    hProd hSign hK hw hν hOrth hRec hUpd hKUpd hTrans hPe hPo hExt
  let DA := Lagrange.nodal A id
  have hinS (x : ℝ) (hx : x ∈ J) : x ∈ S := Finset.mem_union_left A hx
  have hd : d < S.card := by
    change A.card + 1 < (J ∪ A).card
    rw [Finset.card_union_of_disjoint hJA, hJ]
    omega
  have hFSign (F : ℝ[X]) (hF : F = Pe ∨ F = Po) : 0 < F.eval l * F.eval r := by
    have hDsign : D.derivative.eval l * D.derivative.eval r < 0 :=
      consecutiveNodalDerivativeSigns J l r hl hr hlr (fun x hx ↦ hGap x (hinS x hx))
    have hSign' := mul_neg_of_neg_of_pos (hSign F hF).1 (hSign F hF).2
    have hEq :
        (F.eval l * D.derivative.eval l) * (F.eval r * D.derivative.eval r) =
          (F.eval l * F.eval r) * (D.derivative.eval l * D.derivative.eval r) := by ring
    rw [hEq] at hSign'
    by_contra! hN
    exact hSign'.not_ge (mul_nonneg_of_nonpos_of_nonpos hN hDsign.le)
  have hPsign : ∀ᶠ n in atTop, 0 < (P n).eval l * (P n).eval r :=
    eventually_of_both_parities _
      (((hPe l (hinS l hl)).mul (hPe r (hinS r hr))).eventually_const_lt (hFSign Pe (Or.inl rfl)))
      (((hPo l (hinS l hl)).mul (hPo r (hinS r hr))).eventually_const_lt (hFSign Po (Or.inr rfl)))
  have hKsign : ∀ᶠ n in atTop, (K n).eval l * (K n).eval r < 0 := by
    filter_upwards [hPsign] with n hn
    exact dualGapSignChange S l r (K n) (P n) (w n) (H n) (hinS l hl) (hinS r hr) hlr hGap
      (hH n) (hw n l (hinS l hl)).1 (hw n r (hinS r hr)).1 hn (hRec n)
  have hSub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (θ : ℝ), StrictMono ψ ∧ θ ∈ Set.Icc l r ∧
        ∀ j, Tendsto (fun n ↦ (K (φ (ψ n))).coeff j) atTop
          (𝓝 ((DA * (X - C θ)).coeff j)) := by
    obtain ⟨ψ, u, R, b, hψ, hb, hParity, hu, hu0, hR, hCoeff, hCoeff', hRecover⟩ :=
      finiteDualPointwiseCommonSubsequenceLimits J A 1 id w P K Pe Po H h hJA
        (by omega) (fun _ _ _ _ h ↦ h) hh (fun n ↦ (hH n).ne') hK
        (fun n x hx ↦ ⟨(hw n x hx).1.le, (hw n x hx).2⟩) hRec hUpd hHlim hPe hPo hExt hProd φ hφ
    let F := if b = 0 then Pe else Po
    have hF : F = Pe ∨ F = Po := by
      by_cases h : b = 0
      · exact Or.inl (if_pos h)
      · exact Or.inr (if_neg h)
    obtain ⟨θ, hθ, hR'⟩ := fiveNodeCoreLinearRootInGap J l r h u F R hl hr hh hR
      (fun x _ ↦ hu0 x) hRecover (hSign F hF).1 (hSign F hF).2
    exact ⟨ψ, θ, hψ, hθ, fun j ↦ by simpa only [DA, hR'] using hCoeff j⟩
  obtain ⟨N, t, hLoc, hFact, hConv⟩ :=
    fiveNodeExtremeGapSelection A K l r exteriorRight hlr hSide hK hKsign hSub
  let a (n : ℕ) := t n none
  let K' (n : ℕ) := K (N + n)
  let ν' (n : ℕ) := ν (N + n)
  let C' (n : ℕ) := H (N + n) / H (N + n + 1)
  have hPne (n : ℕ) (x : ℝ) (hx : x ∈ S) : (P n).eval x ≠ 0 := by
    intro h0
    have h := hUpd n x hx
    rw [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at h
    exact (hw (n + 1) x hx).1.ne' h
  have hKne (n : ℕ) (x : ℝ) (hx : x ∈ S) : (K n).eval x ≠ 0 := by
    intro h0
    have h := hRec n x hx
    rw [h0, mul_zero, zero_div] at h
    exact mul_ne_zero (hw n x hx).1.ne' (hPne n x hx) h
  have hRatio (x : ℝ) (hx : x ∈ J) :
      Tendsto (fun n ↦ (K (n + 1)).eval x / (K n).eval x) atTop (𝓝 1) := by
    let q (n : ℕ) := (P n).eval x * (P (n + 1)).eval x
    have hE : Tendsto (fun n ↦ q (2 * n)) atTop (𝓝 h) := by
      simpa only [q, hProd x hx] using (hPe x (hinS x hx)).mul (hPo x (hinS x hx))
    have hO : Tendsto (fun n ↦ q (2 * n + 1)) atTop (𝓝 h) := by
      have hInd (n : ℕ) : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      simpa only [q, hInd, Function.comp_def, mul_comm (Po.eval x) (Pe.eval x), hProd x hx] using
        (hPo x (hinS x hx)).mul ((hPe x (hinS x hx)).comp (tendsto_add_atTop_nat 1))
    have hq : Tendsto q atTop (𝓝 h) := tendsto_def.mpr
      (fun U hU ↦ eventually_of_both_parities (fun n ↦ q n ∈ U) (hE.eventually hU) (hO.eventually hU))
    have h := hq.div (hHlim.comp (tendsto_add_atTop_nat 1)) hh.ne'
    rw [div_self hh.ne'] at h
    apply h.congr'
    exact Eventually.of_forall fun n ↦ by
      change q n / H (n + 1) = (K (n + 1)).eval x / (K n).eval x
      rw [hKUpd n x (hinS x hx), eval_mul]
      dsimp only [q]
      field_simp [hKne n x (hinS x hx), (hH (n + 1)).ne']
  let e := !exteriorRight
  have hE : ∀ᶠ n in atTop, a n ∈ Set.Ioo l r ∧ (K' n).IsRoot (a n) ∧
      ∀ x, (K' n).IsRoot x → if e then x ≤ a n else a n ≤ x := by
    apply Eventually.of_forall
    intro n
    have h := hLoc n
    cases exteriorRight <;> exact h
  have hLimRatio :
      let x := if e then r else l
      Tendsto (fun n ↦ (K' (n + 1)).eval x / (K' n).eval x) atTop (𝓝 1) := by
    let x := if e then r else l
    have hx : x ∈ J := by dsimp only [x]; split_ifs <;> assumption
    have hShift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
      simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
    simpa only [K', Function.comp_def, Nat.add_assoc] using (hRatio x hx).comp hShift
  obtain ⟨θ, hStrict, hθ⟩ :=
    dualExtremeLimitOnTail S K' ν' C' a d l r e hd (hinS l hl) (hinS r hr) hGap
      (fun n ↦ hK (N + n)) (fun n ↦ hν (N + n)) (fun n ↦ hKne (N + n)) (fun n ↦ hOrth (N + n))
      (fun n ↦ div_pos (hH _) (hH _))
      (fun n x hx ↦ by simpa only [ν', K', C', Nat.add_assoc] using hTrans (N + n) x hx)
      hE hLimRatio
  have hθGap : θ ∈ Set.Icc l r := isClosed_Icc.mem_of_tendsto hθ
    (Eventually.of_forall fun n ↦ ⟨(hLoc n).1.1.le, (hLoc n).1.2.le⟩)
  let G := DA * (X - C θ)
  have hKEval (z : ℝ) : Tendsto (fun n ↦ (K n).eval z) atTop (𝓝 (G.eval z)) := by
    have hProduct : Tendsto (fun n ↦ ∏ g : ↥A, (z - t n (some g))) atTop
        (𝓝 (∏ g : ↥A, (z - (g : ℝ)))) :=
      tendsto_finsetProd _ fun g _ ↦ (tendsto_const_nhds (x := z)).sub (hConv g)
    have hEq : G.eval z = (z - θ) * ∏ g : ↥A, (z - (g : ℝ)) := by
      simp only [G, DA, eval_mul, eval_sub, eval_X, eval_C, Lagrange.eval_nodal, id_eq]
      rw [← Finset.prod_coe_sort, mul_comm]
    have hKseq (n : ℕ) : (K (N + n)).eval z = (z - a n) * ∏ g : ↥A, (z - t n (some g)) := by
      rw [hFact n, eval_prod]
      simp only [eval_sub, eval_X, eval_C, Fintype.prod_option, a]
    have hL : Tendsto (fun n ↦ (K (N + n)).eval z) atTop (𝓝 (G.eval z)) := by
      simp only [hKseq, hEq]
      exact ((tendsto_const_nhds (x := z)).sub hθ).mul hProduct
    exact (tendsto_add_atTop_iff_nat (f := fun n ↦ (K n).eval z) N).mp
      (by simpa only [Nat.add_comm N] using hL)
  let we (x : ℝ) := if x ∈ J then h * (x - θ) / (D.derivative.eval x * Pe.eval x) else 0
  let wo (x : ℝ) := if x ∈ J then h * (x - θ) / (D.derivative.eval x * Po.eval x) else 0
  have hS : if exteriorRight then l < θ else θ < r := by cases exteriorRight <;> exact hStrict
  refine ⟨θ, we, wo, hθGap, hS, ⟨N, a, hLoc, hθ⟩, hKEval, ?_, ?_, ?_⟩
  · intro x hx
    have hIndex (p : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + p) atTop atTop := by
      rw [tendsto_atTop]
      intro k
      exact (eventually_ge_atTop k).mono fun n h ↦ by omega
    by_cases hxJ : x ∈ J
    · have hD₀ : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hxJ
      have hDA : DA.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node (v := id) fun z hz h ↦
        (Finset.disjoint_left.mp hJA hxJ) (h.symm ▸ hz)
      have hD : D.derivative.eval x ≠ 0 := by
        change (Lagrange.nodal J id).derivative.eval (id x) ≠ 0
        rw [Lagrange.eval_nodal_derivative_eval_node_eq hxJ]
        exact Lagrange.eval_nodal_not_at_node fun z hz h ↦ (Finset.mem_erase.mp hz).1 h.symm
      have hDX : DX.derivative.eval x = D.derivative.eval x * DA.eval x := by
        have hFac : DX = D * DA := by
          change Lagrange.nodal (J ∪ A) id = Lagrange.nodal J id * Lagrange.nodal A id
          unfold Lagrange.nodal
          exact Finset.prod_union hJA
        rw [hFac, derivative_mul]
        simp only [eval_add, eval_mul, hD₀, zero_mul, add_zero]
      have hE : Pe.eval x ≠ 0 := fun h ↦ by have ht := hProd x hxJ; rw [h, zero_mul] at ht; exact hh.ne' ht.symm
      have hO : Po.eval x ≠ 0 := fun h ↦ by have ht := hProd x hxJ; rw [h, mul_zero] at ht; exact hh.ne' ht.symm
      have hRecover (i : ℕ → ℕ) (F : ℝ[X]) (hi : Tendsto i atTop atTop) (hn : F.eval x ≠ 0)
          (hF : Tendsto (fun n ↦ (P (i n)).eval x) atTop (𝓝 (F.eval x))) :
          Tendsto (fun n ↦ w (i n) x) atTop (𝓝 (h * (x - θ) / (D.derivative.eval x * F.eval x))) := by
        have hLim := (((hHlim.comp hi).mul ((hKEval x).comp hi)).div_const (DX.derivative.eval x)).div hF hn
        have hSame : (h * G.eval x / DX.derivative.eval x) / F.eval x =
            h * (x - θ) / (D.derivative.eval x * F.eval x) := by
          simp only [G, eval_mul, eval_sub, eval_X, eval_C, hDX]
          field_simp [hDA, hD, hn]
        rw [← hSame]
        apply hLim.congr'
        exact Eventually.of_forall fun n ↦ (eq_div_iff (hPne (i n) x hx)).mpr (hRec (i n) x hx) |>.symm
      constructor
      · simpa only [add_zero, we, if_pos hxJ] using
          (hRecover _ Pe (hIndex 0) hE (by simpa only [add_zero] using hPe x hx))
      · simpa only [wo, if_pos hxJ] using (hRecover _ Po (hIndex 1) hO (hPo x hx))
    · have hxA := (Finset.mem_union.mp hx).resolve_left hxJ
      constructor
      · simpa only [we, if_neg hxJ, Function.comp_def, add_zero] using (hExt x hxA).comp (hIndex 0)
      · simpa only [wo, if_neg hxJ, Function.comp_def] using (hExt x hxA).comp (hIndex 1)
  · intro x hx
    simp only [we, wo, if_pos hx, and_self]
  · intro x hx
    have hn : x ∉ J := fun h ↦ Finset.disjoint_left.mp hJA h hx
    simp only [we, wo, if_neg hn, and_self]

end RestartedCG
