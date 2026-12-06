module
public import Krylov.SharpComplexContract
public import Krylov.PositiveDiagonal
public import Krylov.PositiveComplexClassification

@[expose] public section
noncomputable section
namespace ForsytheKrylov.SharpComplex
open ClassificationTarget PositiveComplexContract MatrixOperator Filter
open scoped Topology

private theorem unit_limit {n : ℕ} (v : ℕ → CVec n) (y : CVec n)
    (hn : ∀ k,v k ≠ 0)
    (hy : Tendsto (fun k => direction (v k)) atTop (𝓝 y)) : length y = 1 := by
  have hu (k : ℕ) : ‖embed (direction (v k))‖ = 1 := by
    have he : embed (v k) ≠ 0 := by
      intro hz
      exact hn k (congrArg WithLp.ofLp hz)
    change ‖((length (v k))⁻¹ : ℝ) • embed (v k)‖ = 1
    rw [← norm_embed,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  have h := ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).continuousAt.tendsto.comp hy).norm
  change Tendsto (fun k => ‖embed (direction (v k))‖) atTop (𝓝 ‖embed y‖) at h
  simp only [hu] at h
  exact (norm_embed y).symm.trans (tendsto_nhds_unique h tendsto_const_nhds)

theorem restartedCGClassification : SharpComplexContract.RestartedCGClassification := by
  constructor
  · intro n s A b x hs hA hr
    have all := PositiveComplexClassification.outside (by omega : 1 ≤ s)
      (by omega : ¬(4 ≤ s ∧ s+4 ≤ n)) A hA b x false hr
    by_cases hz : ∃ k,residual A b (x k) = 0
    · exact Or.inl hz
    have hn (k : ℕ) : residual A b (x k) ≠ 0 := fun h => hz ⟨k,h⟩
    obtain ⟨ye,he⟩ := (all.resolve_left hz) (0 : Fin 2)
    obtain ⟨yo,ho⟩ := (all.resolve_left hz) (1 : Fin 2)
    change Tendsto (fun k => direction (residual A b (x (2*k+0)))) atTop (𝓝 ye) at he
    simp only [Nat.add_zero] at he
    exact Or.inr ⟨hn,ye,yo,unit_limit _ _ (fun k => hn (2*k)) he,
      unit_limit _ _ (fun k => hn (2*k+1)) ho,he,ho⟩
  · intro s hs
    exact PositiveDiagonal.witness s (s+4) hs le_rfl false

#print axioms restartedCGClassification
end ForsytheKrylov.SharpComplex
