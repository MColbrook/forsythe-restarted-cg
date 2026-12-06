module

public import RestartedCG.FiniteDualInterpolationStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 2000000

theorem finiteDualInterpolationRecovery.{u} : FiniteDualInterpolationRecovery.{u} := by
  intro ι _ S x w H P K hx hH hK hn
  calc
    K = Lagrange.interpolate S x (fun i ↦ K.eval (x i)) :=
      Lagrange.eq_interpolate hx hK
    _ = _ := by
      rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Lagrange.nodal_erase_eq_nodal_div hi, Lagrange.nodalWeight_eq_eval_derivative_nodal hi]
      have he : ((Lagrange.nodal S x).derivative.eval (x i))⁻¹ * K.eval (x i) =
          w i * P.eval (x i) / H := by
        rw [hn i hi]
        calc
          _ = (((Lagrange.nodal S x).derivative.eval (x i))⁻¹ * K.eval (x i)) *
              (H * H⁻¹) := by rw [mul_inv_cancel₀ hH, mul_one]
          _ = _ := by simp only [div_eq_mul_inv]; ring
      change _ = C (w i * P.eval (x i) / H) * Lagrange.nodal (S.erase i) x
      rw [← he, C_mul]
      ring

private theorem eval_weightedNodalInterpolant_at_node {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x b : ι → ℝ) {i : ι} (hi : i ∈ S) :
    (weightedNodalInterpolant S x b).eval (x i) =
      b i * (Lagrange.nodal S x).derivative.eval (x i) := by
  unfold weightedNodalInterpolant
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_eq_single i]
  · rw [Lagrange.eval_nodal_derivative_eval_node_eq hi]
  · intro j _ hj
    rw [Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨Ne.symm hj, hi⟩), mul_zero]
  · intro hn
    exact (hn hi).elim

private theorem weightedNodalInterpolant_union {ι : Type*} [DecidableEq ι] (J A : Finset ι)
    (x b : ι → ℝ) (hJA : Disjoint J A) (hZero : ∀ i ∈ A, b i = 0) :
    weightedNodalInterpolant (J ∪ A) x b =
      Lagrange.nodal A x * weightedNodalInterpolant J x b := by
  unfold weightedNodalInterpolant
  rw [Finset.sum_union hJA, Finset.mul_sum]
  have hz : (∑ i ∈ A, C (b i) * Lagrange.nodal ((J ∪ A).erase i) x) = 0 := by
    exact Finset.sum_eq_zero fun i hi ↦ by rw [hZero i hi, C_0, zero_mul]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hErase : (J ∪ A).erase i = J.erase i ∪ A := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hJA hi)]
  rw [hErase]
  have hProd : Lagrange.nodal (J.erase i ∪ A) x =
      Lagrange.nodal (J.erase i) x * Lagrange.nodal A x := by
    unfold Lagrange.nodal
    rw [Finset.prod_union (hJA.mono_left (Finset.erase_subset _ _))]
  rw [hProd]
  ring

private theorem weightedNodalInterpolant_coeff_tendsto {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x b : ι → ℝ) (a : ℕ → ι → ℝ)
    (h : ∀ i ∈ S, Tendsto (fun n ↦ a n i) atTop (𝓝 (b i))) (j : ℕ) :
    Tendsto (fun n ↦ (weightedNodalInterpolant S x (a n)).coeff j) atTop
      (𝓝 ((weightedNodalInterpolant S x b).coeff j)) := by
  simp only [weightedNodalInterpolant, finsetSum_coeff, coeff_C_mul]
  exact tendsto_finsetSum _ (fun i hi ↦ (h i hi).mul_const _)

theorem finiteDualInterpolationTransport.{u} : FiniteDualInterpolationTransport.{u} := by
  intro ι _ J A d x u w w' P P' K K' Pe Po H H' h S D hJA hJ hx hh hHne hK hDual hDual' hUpd hH hH'
    hw hPe hPo hZero hProd
  let b := fun i ↦ u i * Pe.eval (x i) / h
  let a := fun n i ↦ w n i * (P n).eval (x i) / H n
  let a' := fun n i ↦ w' n i * (P' n).eval (x i) / H' n
  let R := weightedNodalInterpolant J x b
  have hdeg (L : ℝ[X]) (hL : IsMonicOfDegree L (A.card + d)) : L.degree < (S.card : WithBot ℕ) := by
    refine (degree_le_natDegree (p := L)).trans_lt (WithBot.coe_lt_coe.mpr ?_)
    rw [hL.natDegree_eq]
    change A.card + d < (J ∪ A).card
    rw [Finset.card_union_of_disjoint hJA]
    omega
  have hInterp (n : ℕ) : K n = weightedNodalInterpolant S x (a n) :=
    finiteDualInterpolationRecovery S x (w n) (H n) (P n) (K n) hx (hHne n).1
      (hdeg _ (hK n).1) (hDual n)
  have hInterp' (n : ℕ) : K' n = weightedNodalInterpolant S x (a' n) :=
    finiteDualInterpolationRecovery S x (w' n) (H' n) (P' n) (K' n) hx (hHne n).2
      (hdeg _ (hK n).2) (hDual' n)
  have ha (i : ι) (hi : i ∈ S) : Tendsto (fun n ↦ a n i) atTop (𝓝 (b i)) :=
    ((hw i hi).mul (hPe i hi)).div hH hh.ne'
  have ha' (i : ι) (hi : i ∈ S) : Tendsto (fun n ↦ a' n i) atTop (𝓝 (b i)) := by
    have hw₁ : Tendsto (fun n ↦ w' n i) atTop (𝓝 (u i * Pe.eval (x i) ^ 2 / h)) := by
      have ht := ((hw i hi).mul ((hPe i hi).pow 2)).div hH hh.ne'
      change Tendsto (fun n ↦ w n i * (P n).eval (x i) ^ 2 / H n)
        atTop (𝓝 (u i * Pe.eval (x i) ^ 2 / h)) at ht
      simpa only [← fun n ↦ hUpd n i hi] using ht
    have hLimit := (hw₁.mul (hPo i hi)).div hH' hh.ne'
    have hEq : (u i * Pe.eval (x i) ^ 2 / h * Po.eval (x i)) / h = b i := by
      rcases Finset.mem_union.mp hi with hiJ | hiA
      · dsimp only [b]
        field_simp [hh.ne']
        calc
          _ = u i * Pe.eval (x i) * (Pe.eval (x i) * Po.eval (x i)) := by ring
          _ = _ := by rw [hProd i hiJ]
      · simp [b, hZero i hiA]
    rw [← hEq]
    exact hLimit
  have hFactor : weightedNodalInterpolant S x b = Lagrange.nodal A x * R :=
    weightedNodalInterpolant_union J A x b hJA (fun i hi ↦ by simp [b, hZero i hi])
  have hKlim (j : ℕ) :
      Tendsto (fun n ↦ (K n).coeff j) atTop (𝓝 ((Lagrange.nodal A x * R).coeff j)) := by
    simpa only [← hInterp, hFactor] using weightedNodalInterpolant_coeff_tendsto S x b a ha j
  have hKlim' (j : ℕ) :
      Tendsto (fun n ↦ (K' n).coeff j) atTop (𝓝 ((Lagrange.nodal A x * R).coeff j)) := by
    simpa only [← hInterp', hFactor] using weightedNodalInterpolant_coeff_tendsto S x b a' ha' j
  have hMonicLim : IsMonicOfDegree (Lagrange.nodal A x * R) (A.card + d) := by
    apply (isMonicOfDegree_iff _ _).mpr
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      have hz (n : ℕ) : (K n).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt ((hK n).1.natDegree_eq ▸ hj)
      have h₀ : Tendsto (fun n ↦ (K n).coeff j) atTop (𝓝 0) := by
        simp only [hz, tendsto_const_nhds]
      exact tendsto_nhds_unique (hKlim j) h₀
    · have he (n : ℕ) : (K n).coeff (A.card + d) = 1 :=
        ((isMonicOfDegree_iff _ _).mp (hK n).1).2
      have h₁ : Tendsto (fun n ↦ (K n).coeff (A.card + d)) atTop (𝓝 (1 : ℝ)) := by
        simp only [he, tendsto_const_nhds]
      exact tendsto_nhds_unique (hKlim (A.card + d)) h₁
  have hn : IsMonicOfDegree (Lagrange.nodal A x) A.card :=
    ⟨Lagrange.natDegree_nodal, Lagrange.nodal_monic⟩
  refine ⟨R, hn.of_mul_left hMonicLim, hKlim, hKlim', ?_⟩
  intro i hi
  have he := eval_weightedNodalInterpolant_at_node J x b hi
  change R.eval (x i) = b i * (Lagrange.nodal J x).derivative.eval (x i) at he
  have hd : (Lagrange.nodal J x).derivative.eval (x i) ≠ 0 := by
    rw [Lagrange.eval_nodal_derivative_eval_node_eq hi, Lagrange.eval_nodal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    exact sub_ne_zero.mpr (fun hh ↦ hj'.1 ((hx (Finset.mem_union_left _ hi)
      (Finset.mem_union_left _ hj'.2) hh).symm))
  rw [he]
  dsimp only [b]
  field_simp [hh.ne', hd]

end RestartedCG
