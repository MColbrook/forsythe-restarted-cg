module

public import RestartedCG.ReducedODEStatement

@[expose] public section


namespace RestartedCG

open Filter
open scoped BigOperators

theorem reducedODEElimination : reducedODEEliminationStatement := by
  intro n t a u B rho κ β A ell v V D X nodes κprime ellPrime hκne _hNodes
    hκ hEll hAn hu hB hRn hX hDD
  let k₀ := (κ (a t) * (κprime + β (a t))) / (κ (a t)) ^ 2
  let k (h : Fin 2) := (κ (a t) * ellPrime h + ell h (a t) * β (a t) + D h (v (a t))) /
    (κ (a t)) ^ 2
  have hκsq : (κ (a t)) ^ 2 ≠ 0 := pow_ne_zero _ hκne
  have hk₀ : κ (a t) ^ 2 * k₀ = κ (a t) * (κprime + β (a t)) := by
    dsimp only [k₀]
    field_simp [hκsq]
  have hk (h : Fin 2) : κ (a t) ^ 2 * k h =
      κ (a t) * ellPrime h + ell h (a t) * β (a t) + D h (v (a t)) := by
    dsimp only [k]
    field_simp [hκsq]
  have ha := hAn.self_of_nhds
  refine ⟨k₀, k, hk₀, hk, ?_, ?_⟩
  · have hAfunc : deriv a =ᶠ[nhds t] (κ ∘ a) * u :=
      hAn.mono fun s hs ↦ hs.deriv
    have hAraw := ((hκ.comp t ha).mul hu).congr_of_eventuallyEq hAfunc
    apply hAraw.congr_deriv
    simp only [Function.comp_apply, ha.deriv]
    have hforce : κ (a t) * (∑ g : Fin 2, A g (a t) * Real.exp (rho g t)) =
        2 * (∑ g : Fin 2, Real.exp (rho g t) * X g (a t)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [← mul_assoc, hX]
      ring
    rw [← hforce]
    dsimp only [k₀]
    field_simp [hκsq]
    <;> ring
  · intro h
    have hRder := (hRn h).self_of_nhds
    have hObserve := (D h).hasFDerivAt.comp_hasDerivAt t hB
    have hRfunc :
        deriv (rho h) =ᶠ[nhds t]
          (fun s ↦ 2 + (ell h ∘ a) s * u s) + (D h ∘ B) :=
      (hRn h).mono fun s hs ↦ hs.deriv
    have hRraw :=
      ((((hEll h).comp t ha).mul hu).const_add 2 |>.add hObserve).congr_of_eventuallyEq hRfunc
    apply hRraw.congr_deriv
    simp only [Function.comp_apply, hRder.deriv, ha.deriv,
      ContinuousLinearMap.comp_apply, map_add, map_sum, map_smul, smul_eq_mul]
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
    dsimp only [k]
    field_simp [hκsq]
    <;> ring

end RestartedCG

#print axioms RestartedCG.reducedODEElimination
