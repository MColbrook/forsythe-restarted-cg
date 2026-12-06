module

public import RestartedCG.PrescribedRawWeightOrbitStatement
public import RestartedCG.PrescribedRawPolynomialStep
public import RestartedCG.ExactSignedWeightRealization

@[expose] public section


open ProofProject Filter
open scoped Topology

namespace ForsytheCG

set_option maxHeartbeats 850000 in
theorem prescribedRawWeightOrbit : PrescribedRawWeightOrbit := by
  intro q even lam step odd W p A b hInj hLam hEven hSum hFactors hDet hNorm hReturn hNC
  have hOdd (k : ℕ) (i : Fin 8) : 0 < odd k i :=
    div_pos (mul_pos (hEven k i) (sq_pos_of_ne_zero (hFactors k i))) (hNorm k).1
  have hOddSum (k : ℕ) : ∑ i, odd k i = 1 := by
    change ∑ i, prescribedJointRawNumerator i (q,even k)/prescribedJointRawNormalization (q,even k) = 1
    rw [← Finset.sum_div]
    exact div_self (hNorm k).1.ne'
  have hPositive (k : ℕ) (i : Fin 8) : 0 < W k i := by
    obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k
    · simpa only [W,interleaveSequences_even] using hEven j i
    · simpa only [W,interleaveSequences_odd] using hOdd j i
  have hWsum (k : ℕ) : ∑ i, W k i = 1 := by
    obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k
    · simpa only [W,interleaveSequences_even] using hSum j
    · simpa only [W,interleaveSequences_odd] using hOddSum j
  have hWdet (k : ℕ) : (prescribedJointGram (q,W k)).det ≠ 0 := by
    obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k
    · simpa only [W,interleaveSequences_even] using (hDet j).1
    · simpa only [W,interleaveSequences_odd] using (hDet j).2
  have hWnorm (k : ℕ) : 0 < prescribedJointRawNormalization (q,W k) := by
    obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k
    · simpa only [W,interleaveSequences_even] using (hNorm j).1
    · simpa only [W,interleaveSequences_odd] using (hNorm j).2
  have hUpdate (k : ℕ) : W (k+1) = step (W k) := by
    obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k
    · simp only [W,interleaveSequences_odd,interleaveSequences_even,odd]
    · rw [show 2*j+1+1 = 2*(j+1) by omega]
      simpa only [W,interleaveSequences_even,interleaveSequences_odd] using hReturn j
  have hWNC : ¬ ∃ limit, Tendsto (fun k ↦ W (2*k)) atTop (𝓝 limit) := by
    rintro ⟨limit,hl⟩
    exact hNC ⟨limit,by simpa only [W,interleaveSequences_even] using hl⟩
  have hp := fun k ↦ prescribedRawPolynomialStep q (W k) (hWdet k)
  have hEnergy (k : ℕ) : 0 < ∑ i, W k i*(p k).eval (lam i)^2 := by
    have he (i : Fin 8) : (p k).eval (lam i) = prescribedJointResidualFactor i (q,W k) :=
      (hp k).2.2.1 i
    simp_rw [he]
    exact hWnorm k
  have hActual (k : ℕ) (i : Fin 8) :
      W (k+1) i = W k i*(p k).eval (lam i)^2/(∑ j, W k j*(p k).eval (lam j)^2) := by
    rw [hUpdate k]
    exact (hp k).2.2.2.2 i
  have hSeed := exactSignedWeightRealization 8 4 lam W p hInj
    (fun i ↦ zero_lt_one.trans (hLam i).1) hPositive hWsum (fun k ↦ (hp k).1)
    (fun k ↦ (hp k).2.1) hEnergy hActual (fun k ↦ (hp k).2.2.2.1) hWNC
  have hW₀ : W 0 = even 0 := by simpa only [Nat.mul_zero,W] using interleaveSequences_even even odd 0
  simpa only [hW₀] using hSeed

end ForsytheCG
