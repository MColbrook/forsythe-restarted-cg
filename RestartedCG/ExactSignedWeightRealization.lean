module

public import RestartedCG.ExactSignedWeightRealizationStatement

@[expose] public section


open ProofProject Filter
open scoped Topology

namespace ForsytheCG

theorem exactSignedWeightRealization : ExactSignedWeightRealization := by
  classical
  intro n s lam W p A b r _ hlam hW hSum hp₀ hpDeg hEnergy hStep hMoment hNC
  have hr := polynomialResidualOrbit_normalizedSquaredWeight lam W p (fun k i ↦ (hW k i).le)
    hSum hEnergy hStep
  have hActive (k : ℕ) (i : Fin n) : r k i ≠ 0 := by
    intro h
    have he := congrFun (hr k).2 i
    change r k i^2/(∑ j, r k j^2) = W k i at he
    simp only [h,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_div] at he
    exact (hW k i).ne' he.symm
  have hAny (k : ℕ) : ∃ i, r k i ≠ 0 := by
    by_contra hn
    push Not at hn
    have he : ∑ i, (r k i)^2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp only [hn i,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact (hr k).1.ne' he
  have hGal (k : ℕ) (j : Fin s) :
      ∑ i, r (k+1) i * r k i * lam i^(j : ℕ) = 0 := by
    let D : ℝ := ∑ i, r k i^2
    have hD : 0 < D := (hr k).1
    have hSq (i : Fin n) : r k i^2 = W k i*D :=
      (div_eq_iff hD.ne').mp (congrFun (hr k).2 i)
    calc
      _ = D * ∑ i, W k i*(p k).eval (lam i)*lam i^(j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show r (k+1) i = (p k).eval (lam i)*r k i from rfl,
          mul_assoc _ (r k i) (r k i), ← sq, hSq]
        ring
      _ = 0 := by rw [hMoment k j,mul_zero]
  obtain ⟨x,hResidual,hCG,hNever⟩ := exists_neverTerminating_restartedCGTrajectory_diagonal_of_polynomial_sequence
    hlam b r p hp₀ hpDeg (fun _ _ ↦ rfl) hGal hAny
  have hx₀ : x 0 = 0 := by
    funext i
    have hi := congrFun (hResidual 0) i
    change b i-A.mulVec (x 0) i = b i at hi
    simp only [A,Matrix.mulVec_diagonal] at hi
    exact (mul_eq_zero.mp (sub_eq_self.mp hi)).resolve_left (hlam i).ne'
  have hNorm : euclideanNorm b = 1 := by
    have hSq : ∑ i, (b i)^2 = 1 :=
      (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hW 0 i).le).trans (hSum 0)
    simp only [euclideanNorm,dotProduct,← pow_two,hSq,Real.sqrt_one]
  have hWeights (k : ℕ) : spectralWeight (normalizedResidual A b (x k)) = W k := by
    rw [normalizedResidual,hResidual,spectralWeight_normalized_eq_normalizedSquaredWeight _ (hr k).1,(hr k).2]
  refine ⟨x,posDef_diagonal_of_pos hlam,hx₀,hNorm,hx₀ ▸ hCG,hNever,hResidual,?_,hWeights,?_⟩
  · intro k i
    rw [hResidual]
    exact hActive k i
  · rintro ⟨y,hy⟩
    exact hNC ⟨spectralWeight y,by
      simpa only [hWeights] using spectralWeight_tendsto_of_convergesInEuclideanNorm hy⟩

end ForsytheCG
