module

public import RestartedCG.FiveNodeExteriorSingleSideStatement
public import RestartedCG.LogCancellation

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 400000 in
set_option maxRecDepth 1500 in
theorem fiveNodeExteriorSingleSide : FiveNodeExteriorSingleSide := by
  classical
  intro J A α h M Pe Po P H w S D Q q hJA hJ hh hM hPoly hExt hH hLimH hw hUpd hdeg hErr hDecay φ v hφ hv
  by_cases hA : A.Nonempty
  · have hQcore (x : ℝ) (hx : x ∈ J) : Q.eval x = h := by
      have hD : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
      have hEq := congrArg (Polynomial.eval x) hPoly
      change (Q - C h).eval x = (D * (X - C α)).eval x at hEq
      simp only [eval_sub, eval_C, eval_mul, eval_X, hD, zero_mul] at hEq
      exact sub_eq_zero.mp hEq
    have hParity : ∃ (ψ : ℕ → ℕ) (p : ℕ), StrictMono ψ ∧ p ≤ 1 ∧ ∀ n, φ (ψ n) % 2 = p := by
      by_cases hEven : ∃ᶠ n in atTop, φ n % 2 = 0
      · obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop hEven
        exact ⟨ψ, 0, hψ, by decide, h⟩
      · have hOdd : ∃ᶠ n in atTop, φ n % 2 = 1 :=
          ((not_frequently.mp hEven).mono fun n hn ↦
            (Nat.mod_two_eq_zero_or_one (φ n)).resolve_left hn).frequently
        obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop hOdd
        exact ⟨ψ, 1, hψ, le_rfl, h⟩
    obtain ⟨ψ, p, hψ, hp, hmod⟩ := hParity
    let f := φ ∘ ψ
    let j (n : ℕ) := f n / 2
    have hf : StrictMono f := hφ.comp hψ
    have hSplit (n : ℕ) : f n = 2 * j n + p := by
      simpa only [j, show f n % 2 = p from hmod n] using (Nat.div_add_mod (f n) 2).symm
    have hj : StrictMono j := by
      intro a b hab
      have h := hf hab
      rw [hSplit a, hSplit b] at h
      omega
    let W (x : ℝ) := if x ∈ J then v x else 0
    have hW (x : ℝ) (hx : x ∈ S) :
        Tendsto (fun n ↦ w (2 * j n + p) x) atTop (𝓝 (W x)) := by
      have hEq : (fun n ↦ w (2 * j n + p) x) = (fun n ↦ w (f n) x) :=
        funext fun n ↦ congrArg (fun m ↦ w m x) (hSplit n).symm
      rw [hEq]
      by_cases hxJ : x ∈ J
      · have ht : Tendsto (fun n ↦ w (f n) x) atTop (𝓝 (v x)) :=
          ((hv x hxJ).1).comp hψ.tendsto_atTop
        simpa only [W, if_pos hxJ] using ht
      · have hxA := (Finset.mem_union.mp hx).resolve_left hxJ
        have ht : Tendsto (fun n ↦ w (f n) x) atTop (𝓝 0) :=
          (hDecay x hxA).comp hf.tendsto_atTop
        simpa only [W, if_neg hxJ] using ht
    have hTwo (n : ℕ) (x : ℝ) (hx : x ∈ S) :
        w (n + 2) x = w n x * ((q n).eval x / √(H n * H (n + 1))) ^ 2 := by
      rw [show n + 2 = (n + 1) + 1 by omega, hUpd (n + 1) x hx, hUpd n x hx]
      simp only [q, eval_mul, div_pow, Real.sq_sqrt (mul_nonneg (hH n).1.le (hH (n + 1)).1.le)]
      field_simp [(hH n).1.ne', (hH (n + 1)).1.ne']
    have hHull :=
      (spectralLocationOfPersistentNegativeNodes J A J id W w q Q H h M 3
        (by decide) hM hh hJA hQcore hExt (fun n ↦ (hH n).1) (fun n ↦ (hH n).2) hLimH
        (fun n x hx ↦ (hw n x hx).1) (fun n x hx ↦ (hw n x hx).2) hTwo hdeg hErr
        j p hj hW (fun x hx ↦ by simpa only [W, if_pos hx] using (hv x hx).2)
        (fun x hx ↦ by simp only [W, if_neg (fun h ↦ Finset.disjoint_left.mp hJA h hx)])
        (fun _ _ _ _ h ↦ h) (fun _ h ↦ h) (by omega)).2 (by omega) hA
    have hAt (x : ℝ) (hx : x ∈ A) : D.eval x * (x - α) = -2 * h := by
      have hEq := congrArg (Polynomial.eval x) hPoly
      change (Q - C h).eval x = (D * (X - C α)).eval x at hEq
      rw [eval_sub, eval_C, hExt x hx, eval_mul, eval_sub, eval_X, eval_C] at hEq
      linarith only [hEq]
    have hne (x : ℝ) (hx : x ∈ A) : x ≠ α := by
      intro he
      have hEq := hAt x hx
      rw [he, sub_self, mul_zero] at hEq
      linarith only [hEq, hh]
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := h.1
    obtain ⟨y, hy, hy'⟩ := h.2
    have hxα : α < x := lt_of_le_of_ne hx' (hne x hx).symm
    have hyα : y < α := lt_of_le_of_ne hy' (hne y hy)
    have hxD : D.eval x < 0 :=
      neg_of_mul_neg_left (by rw [hAt x hx]; linarith only [hh]) (sub_pos.mpr hxα).le
    have hyD : 0 < D.eval y :=
      pos_of_mul_neg_left (by rw [hAt y hy]; linarith only [hh]) (sub_neg.mpr hyα).le
    let F (g : ℝ) (i : Fin (2 * 3 - J.card)) := D.eval g * g ^ i.val
    let Z := F '' (A : Set ℝ)
    let a := -D.eval x / (D.eval y - D.eval x)
    let b := D.eval y / (D.eval y - D.eval x)
    have hDpos : 0 < D.eval y - D.eval x := by linarith only [hxD, hyD]
    have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hxD.le) hDpos.le
    have hb : 0 ≤ b := div_nonneg hyD.le hDpos.le
    have hSum : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hDpos.ne']
      ring
    have hY : F y ∈ convexHull ℝ Z := subset_convexHull ℝ Z ⟨y, hy, rfl⟩
    have hX : F x ∈ convexHull ℝ Z := subset_convexHull ℝ Z ⟨x, hx, rfl⟩
    have hCombo : a • F y + b • F x ∈ convexHull ℝ Z :=
      convex_convexHull ℝ Z hY hX ha hb hSum
    have h0 : a • F y + b • F x = 0 := by
      funext i
      have hi : i.val = 0 := by have h := i.isLt; omega
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F, hi, pow_zero, mul_one, Pi.zero_apply]
      dsimp only [a, b]
      field_simp [hDpos.ne']
      ring
    rw [h0] at hCombo
    exact hHull hCombo
  · have h : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    exact Or.inl fun g hg ↦ by rw [h] at hg; simp at hg

end RestartedCG
