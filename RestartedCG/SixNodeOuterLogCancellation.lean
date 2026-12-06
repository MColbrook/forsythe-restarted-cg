module

public import RestartedCG.SixNodeOuterLogCancellationStatement
public import RestartedCG.LogCancellation
public import RestartedCG.SixNodeOuterLagrange

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

theorem sixNodeCardinalReproduction : SixNodeCardinalReproduction := by
  intro e g P he hg hP D
  have hDeg : P.degree < ((Finset.univ : Finset (Fin 6)).card : WithBot ℕ) := by
    have hCard : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
    apply degree_le_natDegree.trans_lt
    rw [hCard]
    exact_mod_cast hP
  have hInterp := Lagrange.eq_interpolate he.injective.injOn hDeg
  have hBasis (i : Fin 6) :
      D.eval g / ((g - e i) * D.derivative.eval (e i)) =
        (Lagrange.basis Finset.univ e i).eval g := by
    rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ _) (hg i),
      Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ _)]
    change D.eval g / ((g - e i) * D.derivative.eval (e i)) =
      D.eval g * ((D.derivative.eval (e i))⁻¹ * (g - e i)⁻¹)
    rw [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (Lagrange.interpolate Finset.univ e (fun i ↦ P.eval (e i))).eval g := by
      simp only [hBasis, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
      exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
    _ = P.eval g := congrArg (Polynomial.eval g) hInterp.symm

set_option maxHeartbeats 2000000 in
theorem sixNodeOuterLogCancellation : SixNodeOuterLogCancellation := by
  classical
  intro e g w W q Q H h C φ p D L B he hge hD hh hC hQ hQg hH hHlim hw hUpd hdeg hErr hφ hlim hVan
  let U : Finset (Option (Fin 6)) := Finset.univ.image some
  let V : Finset (Option (Fin 6)) := {none}
  let x : Option (Fin 6) → ℝ := fun i ↦ i.elim g e
  let a : Option (Fin 6) → ℝ := fun i ↦ i.elim 1 L
  let u (n : ℕ) (i : Option (Fin 6)) := w n (x i)
  let v : Option (Fin 6) → ℝ := fun i ↦ i.elim 0 (fun j ↦ W (e j))
  let J := U.filter (fun i ↦ 0 < v i)
  have hU (i : Fin 6) : some i ∈ U := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hi hv
    have h := Finset.mem_singleton.mp hv
    obtain ⟨j, _, h'⟩ := Finset.mem_image.mp hi
    rw [h] at h'
    exact (Option.some_ne_none j) h'
  have hDomain (i : Option (Fin 6)) : x i = g ∨ x i ∈ Set.range e := by
    cases i with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨j, rfl⟩
  have hPos (i : Option (Fin 6)) (hi : i ∈ U) : Q.eval (x i) = h := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact hQ j
  have hNeg (i : Option (Fin 6)) (hi : i ∈ V) : Q.eval (x i) = -h := by
    rw [Finset.mem_singleton.mp hi]
    exact hQg
  have hMoment (P : ℝ[X]) (hp : P.natDegree < 2 * 3) :
      (∑ i ∈ U, a i * P.eval (x i)) = ∑ i ∈ V, a i * P.eval (x i) := by
    simp only [U, V, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
      a, x, Option.elim, one_mul]
    exact sixNodeCardinalReproduction e g P he hge hp
  have hsub (i : Option (Fin 6)) (_hi : i ∈ U ∪ V) :
      Tendsto (fun n ↦ u (2 * φ n + p) i) atTop (𝓝 (v i)) := by
    cases i with
    | none =>
        have hInd : StrictMono (fun n ↦ 2 * φ n + p) := fun _ _ h ↦
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (hφ h) (by decide)) p
        exact hVan.comp hInd.tendsto_atTop
    | some j => exact hlim j
  obtain ⟨hNondec, i, hi, hJ, ha⟩ := cancellationByInterpolation U V J x a v u q Q H h C 3
    (by decide) hC hh hUV hPos hNeg (fun n ↦ (hH n).1) (fun n ↦ (hH n).2) hHlim
    (fun n i _ ↦ (hw n (x i) (hDomain i)).1)
    (fun n i _ ↦ (hw n (x i) (hDomain i)).2)
    (fun n i _ ↦ hUpd n (x i) (hDomain i)) hdeg
    (fun n i _ ↦ hErr n (x i) (hDomain i)) hMoment
    (by simp [V, a]) φ p hφ hsub (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; rfl)
  have hSum (n : ℕ) : logWeightSum (U ∪ V) a u n = B n := by
    unfold logWeightSum
    rw [Finset.sum_union hUV]
    simp only [U, V, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
      a, u, x, Option.elim, one_mul, B, add_comm]
  refine ⟨by simpa only [hSum] using hNondec, ?_⟩
  cases i with
  | none =>
      have hn : (1 : ℝ) < 0 := ha
      exact ((by norm_num : ¬ (1 : ℝ) < 0) hn).elim
  | some i =>
      have hn : ¬ 0 < W (e i) := fun h ↦ hJ (Finset.mem_filter.mpr ⟨hU i, h⟩)
      have h0 : 0 ≤ W (e i) := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim i)
        (fun n ↦ (hw _ _ (Or.inr ⟨i, rfl⟩)).1.le)
      have hzero : W (e i) = 0 := le_antisymm (le_of_not_gt hn) h0
      obtain ⟨hl, hr⟩ := sixNodeOuterLagrangeSigns e g he hD
      exact ⟨fun hg ↦ ((hl hg i).mp ha).elim (fun heq ↦ Or.inl (heq ▸ hzero))
        (fun heq ↦ Or.inr (heq ▸ hzero)),
        fun hg ↦ ((hr hg i).mp ha).elim (fun heq ↦ Or.inl (heq ▸ hzero))
        (fun heq ↦ Or.inr (heq ▸ hzero))⟩

end RestartedCG
