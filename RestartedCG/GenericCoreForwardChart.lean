module

public import RestartedCG.GenericCoreForwardChartStatement
public import ProofProject.GeneralSquaredWeightJointAnalyticity

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped BigOperators Topology

set_option maxHeartbeats 900000 in
theorem coreNodalResiduePolynomial_eq : coreNodalResiduePolynomialStatement := by
  intro s ξ w D hξ
  unfold genericCoreNumerator coreNodalResiduePolynomial
  dsimp only
  refine Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (v := ξ) _ hξ.injOn ?_ ?_
  · have hd : (∑ i,
        C (w i * D.eval (ξ i)) * Lagrange.nodal (Finset.univ.erase i) ξ).natDegree ≤ s + 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add, Lagrange.natDegree_nodal, Finset.card_erase_of_mem hi,
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hd.trans_lt (by omega : s + 1 < s + 2))
  · intro i hi
    rw [eval_finsetSum, Finset.sum_eq_single i]
    · rw [eval_mul, eval_C, Lagrange.eval_nodal_derivative_eval_node_eq hi]
    · intro j hj hji
      rw [eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨hji.symm, hi⟩), mul_zero]
    · exact fun h ↦ False.elim (h hi)

/-- Analyticity of the coefficients of the monic polynomial follows from their finite moment
formula. -/
private theorem analytic_monic_coefficients {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {b : E → Fin s → ℝ} {x : E} (hb : AnalyticAt ℝ b x) :
    SpectralPolynomialCoeffAnalyticAt (fun y ↦ generalMonicPolynomial s (b y)) x := by
  intro n
  have hbcoord (j : Fin s) : AnalyticAt ℝ (fun y ↦ b y j) x :=
    (analyticAt_pi_iff.mp hb) j
  simp only [generalMonicPolynomial, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  exact (hbcoord j).mul analyticAt_const

theorem genericCoreForwardChart_analytic : genericCoreForwardChartStatement := by
  intro E _ _ _ s ξ w x
  dsimp only
  intro hs hξ hw hdet henergy hdetplus
  let Δ (y : E) := Lagrange.nodal Finset.univ (ξ y)
  let D (y : E) := canonicalMonicPolynomial s (ξ y) (w y)
  let wplus (y : E) := generalMonicSquaredWeightMap s (ξ y) (w y)
  let Dplus (y : E) := canonicalMonicPolynomial s (ξ y) (wplus y)
  let ν (y : E) := canonicalMonicEnergy s (ξ y) (w y)
  let Cplus (y : E) := canonicalMonicEnergy s (ξ y) (wplus y)
  have hDval (i : Fin (s + 2)) : AnalyticAt ℝ (fun y ↦ (D y).eval (ξ y i)) x :=
    analyticAt_canonicalMonicPolynomial_comp_eval s ξ w (fun y ↦ ξ y i) hξ hw (hξ i) hdet
  have hν : AnalyticAt ℝ ν x := by
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (hw i).mul ((hDval i).pow 2)
  have hwplus (i : Fin (s + 2)) : AnalyticAt ℝ (fun y ↦ wplus y i) x :=
    ((hw i).mul ((hDval i).pow 2)).div hν henergy
  have hDplusval (i : Fin (s + 2)) : AnalyticAt ℝ (fun y ↦ (Dplus y).eval (ξ y i)) x :=
    analyticAt_canonicalMonicPolynomial_comp_eval s ξ wplus (fun y ↦ ξ y i) hξ hwplus (hξ i) hdetplus
  have hCplus : AnalyticAt ℝ Cplus x := by
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (hwplus i).mul ((hDplusval i).pow 2)
  let N (y : E) := coreNodalResiduePolynomial s (ξ y) (fun i ↦ w y i * (D y).eval (ξ y i))
  let a (y : E) := -(N y).eval 0 / ν y
  have hN : AnalyticAt ℝ (fun y ↦ (N y).eval 0) x := by
    simp only [N, coreNodalResiduePolynomial, eval_finsetSum, eval_mul, eval_C, Lagrange.eval_nodal, zero_sub]
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    apply ((hw i).mul (hDval i)).mul
    apply Finset.analyticAt_fun_prod
    exact fun j _ ↦ (hξ j).neg
  have ha : AnalyticAt ℝ a x := hN.neg.div hν henergy
  have hD : SpectralPolynomialCoeffAnalyticAt D x :=
    analytic_monic_coefficients (analyticAt_generalMonicCoefficients_comp s ξ w hξ hw hdet)
  have hDplus : SpectralPolynomialCoeffAnalyticAt Dplus x :=
    analytic_monic_coefficients (analyticAt_generalMonicCoefficients_comp s ξ wplus hξ hwplus hdetplus)
  have hLinear (c : E → ℝ) (hc : AnalyticAt ℝ c x) :
      SpectralPolynomialCoeffAnalyticAt (fun y ↦ X - C (c y)) x := by
    have hX : SpectralPolynomialCoeffAnalyticAt (fun _ : E ↦ (X : ℝ[X])) x :=
      fun _ ↦ analyticAt_const
    exact hX.sub (spectralPolynomialC_coeffAnalyticAt hc)
  have hΔ : SpectralPolynomialCoeffAnalyticAt Δ x := by
    change SpectralPolynomialCoeffAnalyticAt (fun y ↦ Lagrange.nodal Finset.univ (ξ y)) x
    generalize (Finset.univ : Finset (Fin (s + 2))) = S
    induction S using Finset.induction_on with
    | empty =>
      intro j
      simpa only [Lagrange.nodal, Finset.prod_empty] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : E ↦ (1 : ℝ[X]).coeff j) x)
    | insert i S hi hS =>
      have hi' := (hLinear (fun y ↦ ξ y i) (hξ i)).mul hS
      simpa only [Lagrange.nodal, Finset.prod_insert hi] using hi'
  let F (y : E) := ((X - C (a y)) * D y * Dplus y) /ₘ Δ y
  have hΔmonic (y : E) : IsMonicOfDegree (Δ y) (s + 2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hProd (y : E) : IsMonicOfDegree ((X - C (a y)) * D y * Dplus y) (1 + s + s) :=
    ((isMonicOfDegree_X_sub_one _).mul
      (generalMonicPolynomial_isMonicOfDegree (by omega : 0 < s) _)).mul
        (generalMonicPolynomial_isMonicOfDegree (by omega : 0 < s) _)
  have hProdBound : ∀ᶠ y in 𝓝 x, ((X - C (a y)) * D y * Dplus y).natDegree < 1 + s + s + 1 :=
    Eventually.of_forall fun y ↦ by rw [(hProd y).natDegree_eq]; omega
  have hF : SpectralPolynomialCoeffAnalyticAt F x :=
    (((hLinear a ha).mul hD).mul hDplus).divByMonic hΔ hProdBound (Eventually.of_forall hΔmonic)
  have hFBound : ∀ᶠ y in 𝓝 x, (F y).natDegree < 1 + s + s + 1 := by
    filter_upwards [hProdBound] with y hy
    dsimp only [F]
    rw [natDegree_divByMonic _ (hΔmonic y).monic]
    exact (Nat.sub_le _ _).trans_lt hy
  have hU : AnalyticAt ℝ (fun y ↦ (F y).eval (a y)) x := hF.eval hFBound ha
  have hH := hF.divByMonic (hLinear a ha) hFBound
    (Eventually.of_forall fun y ↦ isMonicOfDegree_X_sub_one (a y))
  exact ha.prod (hU.prod (hCplus.prod (AnalyticAt.pi (fun j : Fin (s - 2) ↦ hH j))))

end RestartedCG

#print axioms RestartedCG.coreNodalResiduePolynomial_eq
#print axioms RestartedCG.genericCoreForwardChart_analytic
