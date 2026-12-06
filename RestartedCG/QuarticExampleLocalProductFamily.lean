module

public import RestartedCG.QuarticExampleLocalDerivativeCalculus

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

theorem prescribedLocalWeightedDerivativeFiniteProduct
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (x : E) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hf : ∀ i, ContDiffAt ℝ 5 (f i) x)
    (hb : ∀ i k, k ≤ 5 → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C * R ^ k)
    (s : Finset ι) :
    ContDiffAt ℝ 5 (fun z ↦ ∏ i ∈ s, f i z) x ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun z ↦ ∏ i ∈ s, f i z) x‖ ≤
      C ^ s.card * ((s.card : ℝ) * R) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hconst : ContDiffAt ℝ 5 (fun _ : E ↦ (1 : ℝ)) x := contDiffAt_const
    refine ⟨by simpa only [Finset.prod_empty] using hconst, ?_⟩
    intro k hk
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_succ_const]
  | @insert a s ha ih =>
    refine ⟨by simpa only [Finset.prod_insert ha, Pi.mul_apply] using (hf a).mul ih.1, ?_⟩
    intro k hk
    have h := prescribedLocalWeightedDerivativeProduct E (f a) (fun z ↦ ∏ i ∈ s, f i z)
      x 5 C (C ^ s.card) R (s.card * R) (hf a) ih.1
      hC (pow_nonneg hC _) hR (mul_nonneg (Nat.cast_nonneg _) hR) (hb a) ih.2 k hk
    simpa only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      pow_succ, add_mul, one_mul, add_comm R, mul_comm C, Pi.mul_apply] using h

end ForsytheCG