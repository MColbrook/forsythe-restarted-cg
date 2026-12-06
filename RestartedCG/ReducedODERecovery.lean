module

public import RestartedCG.ReducedODERecoveryStatement

@[expose] public section


namespace RestartedCG

open scoped BigOperators

theorem reducedODERecovery : reducedODERecoveryStatement := by
  intro n t a B rho κ β A ell v V D X nodes κprime ellPrime k₀ k
  dsimp only
  intro hκne _hNodes hκ hEll ha hk₀ hk hX hDD hA hR hB
  let u : ℝ → ℝ := fun s ↦ deriv a s / κ (a s)
  have hk₀' : κ (a t) * k₀ = κprime + β (a t) := by
    apply mul_left_cancel₀ hκne
    calc
      κ (a t) * (κ (a t) * k₀) = κ (a t) ^ 2 * k₀ := by ring
      _ = κ (a t) * (κprime + β (a t)) := hk₀
  have hκu : κ (a t) * u t = deriv a t := by
    dsimp only [u]
    field_simp [hκne]
  have hforceA : κ (a t) * (∑ g : Fin 2, A g (a t) * Real.exp (rho g t)) =
      2 * (∑ g : Fin 2, Real.exp (rho g t) * X g (a t)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [← mul_assoc, hX]
    ring
  have hu : HasDerivAt u (u t + β (a t) * u t ^ 2 +
      ∑ g : Fin 2, A g (a t) * Real.exp (rho g t)) t := by
    apply (hA.div (hκ.comp t ha) hκne).congr_deriv
    simp only [Function.comp_apply]
    rw [← hforceA, ← hκu]
    field_simp [hκne]
    nlinarith only [congrArg (fun z : ℝ ↦ u t ^ 2 * z) hk₀']
  refine ⟨hu, ?_⟩
  intro h
  have hObs := (D h).hasFDerivAt.comp_hasDerivAt t hB
  apply ((((hR h).sub_const 2).sub ((hEll h).comp t ha |>.mul hu)).sub hObs).congr_deriv
  simp only [Function.comp_apply]
  have hforce :
      2 * (∑ g : Fin 2, Real.exp (rho g t) * reducedDivDiff (X g) (a t) (nodes h)) =
        (∑ g : Fin 2, Real.exp (rho g t) * D h (V g (a t))) +
        ell h (a t) * (∑ g : Fin 2, A g (a t) * Real.exp (rho g t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [show 2 * (Real.exp (rho g t) * reducedDivDiff (X g) (a t) (nodes h)) =
      Real.exp (rho g t) * (2 * reducedDivDiff (X g) (a t) (nodes h)) by ring, ← hDD]
    ring
  rw [mul_sub, hforce]
  change _ = deriv (rho h) t - 2 - ell h (a t) * u t - D h (B t)
  have hB' : (D h) (B t + (deriv a t / κ (a t)) ^ 2 • v (a t) +
       ∑ g : Fin 2, Real.exp (rho g t) • V g (a t)) =
      D h (B t) + u t ^ 2 * D h (v (a t)) +
       ∑ g : Fin 2, Real.exp (rho g t) * D h (V g (a t)) := by
    simp [u, map_add, map_smul]
  rw [hB', ← hκu]
  nlinarith only [congrArg (fun z : ℝ ↦ u t ^ 2 * z) (hk h)]

end RestartedCG

#print axioms RestartedCG.reducedODERecovery
