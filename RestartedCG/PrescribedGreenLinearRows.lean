module

public import RestartedCG.PrescribedGreenLinearRowsStatement
public import RestartedCG.QuarticExampleConvolution

@[expose] public section


namespace ForsytheCG

theorem prescribedGreenLinearRows : PrescribedGreenLinearRows := by
  intro E _ _ _ N K D st cu g hN hK hD hSt hCu hg n
  let w : ℝ := Real.sqrt ((N + n : ℕ) : ℝ)
  let a (i : ℕ) := st (N + n) (N + i + 1) (g i)
  let b (i : ℕ) := cu (N + n) (N + (n + i) + 1) (g (n + i))
  have hw : 0 < w := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < N + n by omega)
  obtain ⟨hRowSummable, _, _, hRow⟩ := prescribedGreenScalarRows N n hN
  have ha (i : ℕ) (hi : i < n) : ‖a i‖ ≤ (K * D / w) * prescribedStableRowScalar N n i := by
    calc
      _ ≤ ‖st (N + n) (N + i + 1)‖ * ‖g i‖ := (st _ _).le_opNorm _
      _ ≤ (K * (((N + i + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (3/4 : ℝ)) *
          (D / (((N + i : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul (hSt n i hi) (hg i) (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [prescribedStableRowScalar]
        change _ = (K * D / w) * (w * _ / _)
        field_simp [hw.ne']
  have hb (i : ℕ) : ‖b i‖ ≤ (K * D / w) * prescribedBackwardRowScalar N n i := by
    calc
      _ ≤ ‖cu (N + n) (N + (n + i) + 1)‖ * ‖g (n + i)‖ := (cu _ _).le_opNorm _
      _ ≤ (K * (((N + (n + i) + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) *
          (D / (((N + (n + i) : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul (hCu n i) (hg (n + i)) (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [prescribedBackwardRowScalar, Nat.add_assoc]
        simp only [← Nat.add_assoc]
        change _ = (K * D / w) * (w * _ / _)
        field_simp [hw.ne']
  have hAbs : Summable (fun i ↦ ‖b i‖) := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hb
    (hRowSummable.mul_left (K * D / w))
  refine ⟨hAbs.of_norm, ?_⟩
  change ‖w • ((∑ i ∈ Finset.range n, a i) - ∑' i, b i)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  have haSum : ‖∑ i ∈ Finset.range n, a i‖ ≤
      (K * D / w) * ∑ i ∈ Finset.range n, prescribedStableRowScalar N n i := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi ↦ ha i (Finset.mem_range.mp hi)))
  have hbSum : ‖∑' i, b i‖ ≤ (K * D / w) * ∑' i, prescribedBackwardRowScalar N n i := by
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hAbs).trans (hAbs.tsum_le_tsum hb (hRowSummable.mul_left (K * D / w)))
  calc
    _ ≤ w * ((K * D / w) * (∑ i ∈ Finset.range n, prescribedStableRowScalar N n i) +
        (K * D / w) * ∑' i, prescribedBackwardRowScalar N n i) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add haSum hbSum)) hw.le
    _ = K * D * ((∑ i ∈ Finset.range n, prescribedStableRowScalar N n i) +
        ∑' i, prescribedBackwardRowScalar N n i) := by field_simp [hw.ne']
    _ ≤ K * D * ((44 / 3) / Real.sqrt N) := mul_le_mul_of_nonneg_left hRow (mul_nonneg hK hD)
    _ = _ := by ring

end ForsytheCG
