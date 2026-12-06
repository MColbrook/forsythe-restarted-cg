module

public import RestartedCG.GenericExternalKernelFormulaStatement

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem genericExternalKernelFormula : GenericExternalKernelFormula := by
  intro s ξ w P a g c Δ K f d hs hξ hP hxa hxg hga hPa hPg hc hW
  classical
  let L : ℝ[X] := C (f a) + (X - C a) * C d
  let D : ℝ[X] := (X - C a) * (X - C g)
  let N : ℝ[X] := Δ - P * (L + D)
  have hΔ : IsMonicOfDegree Δ (s+2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hD : IsMonicOfDegree D 2 := by
    refine ⟨?_, (monic_X_sub_C a).mul (monic_X_sub_C g)⟩
    dsimp only [D]
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]
  have hL : L.natDegree ≤ 1 := by
    dsimp only [L]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  have hN : N.natDegree < s + 2 := by
    have hpd : IsMonicOfDegree (P * D) (s + 2) := hP.mul hD
    have hpL : (P * L).natDegree < s + 2 :=
      natDegree_mul_le.trans_lt (by rw [hP.natDegree_eq]; omega)
    have hSub : (Δ - P * D).natDegree < s + 2 :=
      hΔ.natDegree_sub_lt (by omega) hpd
    have hEq : N = (Δ - P * D) + -(P * L) := by dsimp only [N]; ring
    rw [hEq]
    exact (natDegree_add_le _ _).trans_lt (max_lt hSub (by simpa only [natDegree_neg] using hpL))
  have hfg : f a + (g-a) * d = f g := by
    dsimp only [d]
    field_simp [sub_ne_zero.mpr hga]
    ring
  have hNa : N.eval a = 0 := by
    simp only [N, L, D, eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, zero_mul, add_zero, f]
    field_simp [hPa]
    simp
  have hNg : N.eval g = 0 := by
    simp only [N, L, D, eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, mul_zero, add_zero]
    rw [hfg]
    dsimp only [f]
    field_simp [hPg]
    simp
  obtain ⟨F, hF⟩ := (dvd_iff_isRoot.mpr hNa : X - C a ∣ N)
  have hFg : F.eval g = 0 := by
    rw [hF, eval_mul, eval_sub, eval_X, eval_C] at hNg
    exact (mul_eq_zero.mp hNg).resolve_left (sub_ne_zero.mpr hga)
  obtain ⟨Y, hY⟩ := (dvd_iff_isRoot.mpr hFg : X - C g ∣ F)
  have hDvd : D ∣ N := ⟨Y, by rw [hF, hY]; exact (mul_assoc _ _ _).symm⟩
  have hDiv : D * (N /ₘ D) = N := by
    have hh := modByMonic_add_div N D
    rw [(modByMonic_eq_zero_iff_dvd hD.monic).mpr hDvd, zero_add] at hh
    exact hh
  have hK : K = C (P.eval g / c) * (N /ₘ D) := rfl
  have hKdegree : K.natDegree < s := by
    rw [hK]
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [natDegree_divByMonic _ hD.monic, hD.natDegree_eq]
    omega
  have hFormula (t : ℝ) : (t-a) * (t-g) * K.eval t =
      P.eval g / c * (Δ.eval t - P.eval t * (f a + (t-a)*d + (t-a)*(t-g))) := by
    have hh := congrArg (fun F : ℝ[X] ↦ F.eval t) hDiv
    simp only [D, N, L, eval_sub, eval_add, eval_mul, eval_X, eval_C] at hh
    rw [hK, eval_mul, eval_C, ← mul_assoc, mul_comm ((t-a)*(t-g)) (P.eval g / c), mul_assoc, hh]
  refine ⟨hKdegree, hFormula, ?_⟩
  intro v hv
  have hG (i : Fin (s+2)) : g - ξ i ≠ 0 := sub_ne_zero.mpr (hxg i).symm
  have hA (i : Fin (s+2)) : ξ i - a ≠ 0 := sub_ne_zero.mpr (hxa i)
  have hLinear (i : Fin (s+2)) : f a + (ξ i - a) * d = f g + (ξ i - g) * d := by
    linear_combination hfg
  have hNodal (i : Fin (s+2)) : w i * K.eval (ξ i) =
      P.eval g * (f g / (g - ξ i) - d - (ξ i - a)) / Δ.derivative.eval (ξ i) := by
    have hh := hFormula (ξ i)
    have hXi : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    rw [hXi, hLinear] at hh
    have hkg : K.eval (ξ i) =
        P.eval g / c * P.eval (ξ i) * (f g / (g - ξ i) - d - (ξ i - a)) / (ξ i - a) := by
      apply (mul_left_cancel₀ (mul_ne_zero (hA i) (sub_ne_zero.mpr (hxg i))))
      rw [hh]
      field_simp [hA i, hG i, hc]
      ring
    rw [hkg]
    calc
      _ = (w i * P.eval (ξ i)) *
          (P.eval g / c * (f g / (g - ξ i) - d - (ξ i - a)) / (ξ i - a)) := by ring
      _ = _ := by
        rw [hW i]
        field_simp [hc, hA i, hG i]
  have hTop (v₀ : ℝ[X]) (hv₀ : v₀.natDegree < s+1) :
      ∑ i, v₀.eval (ξ i) / Δ.derivative.eval (ξ i) = 0 := by
    have hh := twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff ξ hξ (by omega)
      (R := v₀) (by omega)
    exact hh.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hTopLin : ∑ i, (ξ i - a) * v.eval (ξ i) / Δ.derivative.eval (ξ i) = 0 := by
    have h := hTop ((X - C a) * v) (natDegree_mul_le.trans_lt (by rw [natDegree_X_sub_C]; omega))
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using h
  have hInterp : Lagrange.interpolate Finset.univ ξ (fun i ↦ v.eval (ξ i)) = v := by
    have hdeg : v.degree < ((Finset.univ : Finset (Fin (s+2))).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (show v.natDegree < s+2 by omega))
    exact (Lagrange.eq_interpolate hξ.injOn hdeg).symm
  have hBary := Lagrange.eval_interpolate_not_at_node (s := Finset.univ)
    (r := fun i ↦ v.eval (ξ i)) (fun i _ ↦ (hxg i).symm)
  rw [hInterp] at hBary
  have hBary' : v.eval g = Δ.eval g *
      ∑ i, (v.eval (ξ i) / (g - ξ i)) / Δ.derivative.eval (ξ i) := by
    convert hBary using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi]
    ring
  calc
    _ = P.eval g * (f g * ∑ i, (v.eval (ξ i) / (g - ξ i)) / Δ.derivative.eval (ξ i) -
        d * (∑ i, v.eval (ξ i) / Δ.derivative.eval (ξ i)) -
        ∑ i, (ξ i - a) * v.eval (ξ i) / Δ.derivative.eval (ξ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hNodal]
      ring
    _ = _ := by
      rw [hTop v (by omega), mul_zero, sub_zero, hTopLin, sub_zero, ← mul_assoc, show P.eval g * f g = Δ.eval g by
        dsimp only [f]
        field_simp [hPg], ← hBary']

end RestartedCG
