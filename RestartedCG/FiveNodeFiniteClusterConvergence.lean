module

public import RestartedCG.FiveNodeFiniteClusterConvergenceStatement
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimits
public import RestartedCG.RootPairConvergence

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 3000000 in
theorem fiveNodeFiniteClusterConvergence : FiveNodeFiniteClusterConvergence := by
  classical
  intro J A w P K Pe Po H h S DX hJA hJ hh hH hK hw hRec hUpd hHlim hPe hPo hExt hProd hNo p hp
  let F := if p = 0 then Pe else Po
  let D := Lagrange.nodal J id
  let f (n : ℕ) (x : ↥J) := w (2 * n + p) x
  let B : Set (↥J → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hJin (x : ℝ) (hx : x ∈ J) : x ∈ S := Finset.mem_union_left A hx
  have hfB (n : ℕ) : f n ∈ B := fun x _ ↦
    ⟨(hw _ x (hJin _ x.property)).1.le, (hw _ x (hJin _ x.property)).2⟩
  have hFne (x : ℝ) (hx : x ∈ J) : F.eval x ≠ 0 := by
    have hn : Pe.eval x * Po.eval x ≠ 0 := by rw [hProd x hx]; exact hh.ne'
    have hPe' : Pe.eval x ≠ 0 := fun h ↦ hn (by rw [h, zero_mul])
    have hPo' : Po.eval x ≠ 0 := fun h ↦ hn (by rw [h, mul_zero])
    by_cases hp : p = 0
    · simpa only [F, if_pos hp] using hPe'
    · simpa only [F, if_neg hp] using hPo'
  have hDne (x : ℝ) (hx : x ∈ J) : D.derivative.eval x ≠ 0 := by
    change (Lagrange.nodal J id).derivative.eval (id x) ≠ 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hx]
    exact Lagrange.eval_nodal_not_at_node fun y hy h ↦ (Finset.mem_erase.mp hy).1 h.symm
  let v (z : ↥J) (x : ↥J) := h * ((x : ℝ) - z) / (D.derivative.eval (x : ℝ) * F.eval (x : ℝ))
  have hProdLimit (x : ℝ) (hx : x ∈ J) :
      Tendsto (fun n ↦ (P (2 * n + p)).eval x * (P (2 * n + p + 1)).eval x) atTop (𝓝 h) := by
    by_cases hp₀ : p = 0
    · simpa only [hp₀, add_zero, hProd x hx] using (hPe x (hJin x hx)).mul (hPo x (hJin x hx))
    · have hp₁ : p = 1 := by omega
      have hNext (n : ℕ) : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      simp only [hp₁, hNext]
      simpa only [mul_comm (Po.eval x) (Pe.eval x), hProd x hx, Function.comp_def] using
        (hPo x (hJin x hx)).mul ((hPe x (hJin x hx)).comp (tendsto_add_atTop_nat 1))
  have hIndex (r : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + r) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    exact (eventually_ge_atTop k).mono fun n h ↦ by omega
  have hStep : Tendsto (fun n ↦ dist (f (n + 1)) (f n)) atTop (𝓝 0) := by
    have hDiff : Tendsto (fun n ↦ f (n + 1) - f n) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro x
      let t (n : ℕ) := 2 * n + p
      let c (n : ℕ) := ((P (t n)).eval (x : ℝ) * (P (t n + 1)).eval (x : ℝ)) ^ 2 / (H (t n) * H (t n + 1))
      have hEnergy : Tendsto (fun n ↦ H (t n) * H (t n + 1)) atTop (𝓝 (h * h)) :=
        (hHlim.comp (hIndex p)).mul
          (hHlim.comp ((tendsto_add_atTop_nat 1).comp (hIndex p)))
      have hC : Tendsto c atTop (𝓝 1) := by
        have ht := ((hProdLimit x x.property).pow 2).div hEnergy (mul_ne_zero hh.ne' hh.ne')
        change Tendsto c atTop (𝓝 (h ^ 2 / (h * h))) at ht
        simpa only [pow_two, div_self (mul_ne_zero hh.ne' hh.ne')] using ht
      have hE : Tendsto (fun n ↦ |c n - 1|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using (hC.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
      have hEq (n : ℕ) : f (n + 1) x - f n x = f n x * (c n - 1) := by
        change w (2 * (n + 1) + p) x - w (t n) x = _
        rw [show 2 * (n + 1) + p = t n + 1 + 1 by dsimp [t]; omega,
          hUpd (t n + 1) x (hJin _ x.property), hUpd (t n) x (hJin _ x.property)]
        change w (t n) x * (P (t n)).eval (x : ℝ) ^ 2 / H (t n) *
            (P (t n + 1)).eval (x : ℝ) ^ 2 / H (t n + 1) - w (t n) x = w (t n) x * (c n - 1)
        dsimp only [c]
        field_simp [(hH (t n)).ne', (hH (t n + 1)).ne']
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      change dist (f (n + 1) x - f n x) 0 < ε
      rw [Real.dist_eq, sub_zero, hEq, abs_mul, abs_of_nonneg (hw _ x (hJin _ x.property)).1.le]
      have hB := hN n hn
      rw [Real.dist_eq, sub_zero, abs_abs] at hB
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw _ x (hJin _ x.property)).2).trans_lt hB
    simpa only [dist_eq_norm, norm_zero] using hDiff.norm
  have hFinite
      (u : ↥J → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hu : Tendsto (f ∘ φ) atTop (𝓝 u)) :
      u ∈ Set.range v := by
    let k (n : ℕ) := 2 * φ n + p
    have hk : StrictMono k := fun _ _ h ↦
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hφ h) (by decide)) p
    obtain ⟨ψ, U, R, b, hψ, hb, hParity, hU, hU0, hR, hLim, hLim', hRec⟩ :=
      finiteDualPointwiseCommonSubsequenceLimits J A 1 id w P K Pe Po H h hJA
        (by omega) (fun _ _ _ _ h ↦ h) hh (fun n ↦ (hH n).ne') hK
        (fun n x hx ↦ ⟨(hw n x hx).1.le, (hw n x hx).2⟩) hRec hUpd hHlim hPe hPo
        hExt hProd k hk
    have hbEq : b = p := by have h := hParity 0; dsimp [k] at h; omega
    have hMatch (x : ↥J) : u x = U x :=
      tendsto_nhds_unique ((continuous_apply x).continuousAt.tendsto.comp
        (hu.comp hψ.tendsto_atTop)) (hU x (hJin _ x.property))
    have hMiss : ∃ z : ↥J, U z = 0 := by
      by_contra! h
      apply hNo (k ∘ ψ) U (hk.comp hψ)
      intro x hx
      exact ⟨hU x (hJin x hx), lt_of_le_of_ne (hU0 x) (h ⟨x, hx⟩).symm⟩
    obtain ⟨z, hz⟩ := hMiss
    have hRecF (x : ↥J) : U x * F.eval (x : ℝ) = h * R.eval (x : ℝ) / D.derivative.eval (x : ℝ) := by
      simpa only [hbEq, F, id_eq, D] using hRec x x.property
    have hRz : R.eval (z : ℝ) = 0 := by
      have h := (eq_div_iff (hDne z z.property)).mp (hRecF z)
      rw [hz, zero_mul, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hh.ne'
    have hLinear : R = X - C (z : ℝ) := by
      have hf := hR.monic.eq_X_add_C hR.natDegree_eq
      rw [hf, eval_add, eval_X, eval_C] at hRz
      have hc : R.coeff 0 = -(z : ℝ) := by linarith
      rw [hf, hc, map_neg, sub_eq_add_neg]
    refine ⟨z, funext fun x ↦ ?_⟩
    rw [hMatch]
    have hEq := (eq_div_iff (hDne x x.property)).mp (hRecF x)
    rw [hLinear, eval_sub, eval_X, eval_C] at hEq
    symm
    change U x = h * ((x : ℝ) - z) / (D.derivative.eval (x : ℝ) * F.eval (x : ℝ))
    apply (eq_div_iff (mul_ne_zero (hDne x x.property) (hFne x x.property))).mpr
    simpa only [mul_assoc, mul_comm (D.derivative.eval (x : ℝ)) (F.eval (x : ℝ))] using hEq
  obtain ⟨u, hu, huLim⟩ := compactFiniteClusterConvergence (↥J → ℝ) B (Set.range v)
    f hB hfB (Set.finite_range _) hStep hFinite
  obtain ⟨z, rfl⟩ := hu
  let U (x : ℝ) := if hx : x ∈ J then v z ⟨x, hx⟩ else 0
  refine ⟨z, U, z.property, ?_, ?_, ?_, ?_⟩
  · simp only [U, dif_pos z.property, v, sub_self, mul_zero, zero_div]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simpa only [U, dif_pos hx, Function.comp_def, f] using
        (continuous_apply (⟨x, hx⟩ : ↥J)).continuousAt.tendsto.comp huLim
    · have hn : x ∉ J := fun h ↦ Finset.disjoint_left.mp hJA h hx
      simpa only [U, dif_neg hn, Function.comp_def] using (hExt x hx).comp (hIndex p)
  · intro x hx
    have hx' := Finset.mem_erase.mp hx
    have hxJ := hx'.2
    have hDx : D.derivative.eval x = (x - z) * (Lagrange.nodal (J.erase z) id).derivative.eval x := by
      have hN : D = (X - C (z : ℝ)) * Lagrange.nodal (J.erase z) id :=
        Lagrange.nodal_eq_mul_nodal_erase (v := id) z.property
      have hZ : (Lagrange.nodal (J.erase z) id).eval x = 0 :=
        Lagrange.eval_nodal_at_node (v := id) hx
      rw [hN, derivative_mul]
      simp only [eval_add, eval_mul, hZ, mul_zero, zero_add, eval_sub, eval_X, eval_C]
    have hvx : 0 ≤ v z ⟨x, hxJ⟩ := le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((continuous_apply (⟨x, hxJ⟩ : ↥J)).continuousAt.tendsto.comp huLim)
      (fun n ↦ (hw _ x (hJin _ hxJ)).1.le)
    have hNum : x - (z : ℝ) ≠ 0 := sub_ne_zero.mpr hx'.1
    have hvne : v z ⟨x, hxJ⟩ ≠ 0 :=
      div_ne_zero (mul_ne_zero hh.ne' hNum) (mul_ne_zero (hDne x hxJ) (hFne x hxJ))
    refine ⟨by simpa only [U, dif_pos hxJ] using (lt_of_le_of_ne hvx hvne.symm), ?_⟩
    rw [show U x = v z ⟨x, hxJ⟩ by simp only [U, dif_pos hxJ]]
    change h * (x - (z : ℝ)) / (D.derivative.eval x * F.eval x) = _
    rw [hDx, mul_comm h, mul_assoc, mul_div_mul_left _ _ hNum]
  · intro x hx
    have h : x ∉ J := fun h ↦ Finset.disjoint_left.mp hJA h hx
    simp only [U, dif_neg h]

end RestartedCG
