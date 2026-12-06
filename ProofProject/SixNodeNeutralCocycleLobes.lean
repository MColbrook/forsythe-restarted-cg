module

public import ProofProject.SixNodeNeutralCocycleCluster
public import ProofProject.SixNodeRootRectangle
public import ProofProject.SixNodeFixedCycleSigns

@[expose] public section


/-!
# Ordered lobe alternatives for the direct six-node cocycle

The coordinate-free cluster restriction supplied by the direct neutral
cocycle is converted here into the three sign rows of the six-node estimates, hence into
the root-face alternatives. This is elementary sign bookkeeping
for the ordinary six-point Lagrange basis.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Barycentric form of a six-node Lagrange cardinal. -/
theorem sixNodeLagrangeCoeff_eq_nodal_eval_mul
    {lam : Fin 6 → ℝ} {h : ℝ} (i : Fin 6) (hi : h ≠ lam i) :
    sixNodeLagrangeCoeff lam h i =
      (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam i * (h - lam i)⁻¹) := by
  simpa [sixNodeLagrangeCoeff, sixNodeNodalPolynomial,
    sixNodeNodalWeight] using
      (Lagrange.eval_basis_not_at_node
        (s := (Finset.univ : Finset (Fin 6)))
        (v := lam) (i := i) (x := h) (Finset.mem_univ i) hi)

/-- Lagrange cardinals are unchanged by the canonical increasing reindexing
of a six-element completion. -/
theorem sixNodeCompletionLagrangeCoeff_orderedIndex
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) (external : ι) (j : Fin 6) :
    sixNodeCompletionLagrangeCoeff lam data.completion external
        (orderedSpectralIndexEquiv lam hlam data.completion hcard j) =
      sixNodeLagrangeCoeff
        (orderedCompletionSpectrum hlam data hcard) (lam external) j := by
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hdegLeft :
      (Lagrange.basis data.completion lam (e j)).degree <
        ((Finset.univ : Finset (Fin 6)).card : WithBot ℕ) := by
    rw [Lagrange.degree_basis hlam.injOn (e j).property]
    simp [hcard]
    norm_num
  have hdegRight :
      (Lagrange.basis (Finset.univ : Finset (Fin 6)) mu j).degree <
        ((Finset.univ : Finset (Fin 6)).card : WithBot ℕ) := by
    rw [Lagrange.degree_basis hmu.injOn (Finset.mem_univ j)]
    simp
    norm_num
  have hbasis :
      Lagrange.basis data.completion lam (e j) =
        Lagrange.basis (Finset.univ : Finset (Fin 6)) mu j := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq
      (Finset.univ : Finset (Fin 6)) hmu.injOn hdegLeft hdegRight
    intro k _hk
    change
      (Lagrange.basis data.completion lam (e j)).eval (lam (e k)) =
        (Lagrange.basis (Finset.univ : Finset (Fin 6)) mu j).eval (mu k)
    by_cases hjk : j = k
    · subst k
      rw [Lagrange.eval_basis_self hlam.injOn (e j).property,
        Lagrange.eval_basis_self hmu.injOn (Finset.mem_univ j)]
    · have hejk : (e j : ι) ≠ (e k : ι) := by
        intro heq
        apply hjk
        exact e.injective (Subtype.ext heq)
      rw [Lagrange.eval_basis_of_ne hejk (e k).property,
        Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)]
  have heval := congrArg
    (fun P : ℝ[X] ↦ P.eval (lam external)) hbasis
  simpa [sixNodeCompletionLagrangeCoeff, sixNodeLagrangeCoeff,
    e, mu, orderedCompletionSpectrum] using heval

/-- Ordered-coordinate version of the direct cocycle cluster restriction. -/
theorem exists_zero_orderedCompletion_of_negative_lagrangeCoeff_of_neutral
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w Filter.atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ j : Fin 6, w j = 0 ∧
      sixNodeLagrangeCoeff
        (orderedCompletionSpectrum hlam data hcard) (lam external) j < 0 := by
  obtain ⟨i, hi, hzero, hneg⟩ :=
    exists_zero_completion_of_negative_lagrangeCoeff_of_neutral
      hlam hblock hnonzero data hcard hneutral hw
  let e : Fin 6 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let j : Fin 6 := e.symm ⟨i, hi⟩
  have hej : e j = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
  have hindex : (e j : ι) = i := congrArg Subtype.val hej
  have hindex' :
      (orderedSpectralIndexEquiv lam hlam data.completion hcard j : ι) = i := by
    simpa [e] using hindex
  refine ⟨j, ?_, ?_⟩
  · calc
      w j = orderedCompletionExtension hlam data hcard w (e j) :=
        (orderedCompletionExtension_orderedIndex hlam data hcard w j).symm
      _ = orderedCompletionExtension hlam data hcard w i := by rw [hindex]
      _ = 0 := hzero
  · rw [← sixNodeCompletionLagrangeCoeff_orderedIndex
      hlam data hcard external j]
    rw [hindex']
    exact hneg

/-- The limiting pair of cubics on a six-element completion has the global
fixed-sheet product identity. -/
theorem ThreeStepCompletionData.ordered_sixNode_limit_fixedSheet
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    threeStepLimitPolynomial data.cEven *
        threeStepLimitPolynomial data.cOdd =
      sixNodeNodalPolynomial (orderedCompletionSpectrum hlam data hcard) +
        Polynomial.C data.energy := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  apply sixNode_fixedSheet_of_product_at_nodes hmu
    (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
    (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)
  intro i
  simpa [mu] using data.ordered_completion_equation hlam hcard i

/-- A neutral external coordinate evaluates the ordered nodal sextic to
`-2H`, and hence lies in a negative lobe. -/
theorem ThreeStepCompletionData.ordered_sixNode_nodal_eval_neutral
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external) :
    (sixNodeNodalPolynomial
      (orderedCompletionSpectrum hlam data hcard)).eval (lam external) =
        -2 * data.energy := by
  have hfixed := data.ordered_sixNode_limit_fixedSheet hlam hcard
  have heval := congrArg
    (fun P : ℝ[X] ↦ P.eval (lam external)) hfixed
  simp only [Polynomial.eval_mul, threeStepLimitPolynomial_eval,
    Polynomial.eval_add, Polynomial.eval_C] at heval
  dsimp [ThreeStepCompletionNeutralIndex] at hneutral
  linarith

/-- The nodal sextic is negative on its left lobe. -/
theorem sixNodeNodalPolynomial_neg_on_leftLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 0) (lam 1)) :
    (sixNodeNodalPolynomial lam).eval h < 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval h =
      (h - lam 0) * (h - lam 1) * (h - lam 2) *
        (h - lam 3) * (h - lam 4) * (h - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < h - lam 0 := sub_pos.mpr hh.1
  have h1 : h - lam 1 < 0 := sub_neg.mpr hh.2
  have h2 : h - lam 2 < 0 := sub_neg.mpr (lt_trans hh.2 h12)
  have h3 : h - lam 3 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans hh.2 h12) h23)
  have h4 : h - lam 4 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans (lt_trans hh.2 h12) h23) h34)
  have h5 : h - lam 5 < 0 := sub_neg.mpr
    (lt_trans (lt_trans (lt_trans (lt_trans hh.2 h12) h23) h34) h45)
  exact mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2) h3) h4) h5

/-- The nodal sextic is negative on its middle lobe. -/
theorem sixNodeNodalPolynomial_neg_on_middleLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 2) (lam 3)) :
    (sixNodeNodalPolynomial lam).eval h < 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval h =
      (h - lam 0) * (h - lam 1) * (h - lam 2) *
        (h - lam 3) * (h - lam 4) * (h - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < h - lam 0 :=
    sub_pos.mpr (lt_trans (lt_trans h01 h12) hh.1)
  have h1 : 0 < h - lam 1 := sub_pos.mpr (lt_trans h12 hh.1)
  have h2 : 0 < h - lam 2 := sub_pos.mpr hh.1
  have h3 : h - lam 3 < 0 := sub_neg.mpr hh.2
  have h4 : h - lam 4 < 0 := sub_neg.mpr (lt_trans hh.2 h34)
  have h5 : h - lam 5 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans hh.2 h34) h45)
  exact mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos h0 h1) h2) h3) h4) h5

/-- The nodal sextic is negative on its right lobe. -/
theorem sixNodeNodalPolynomial_neg_on_rightLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 4) (lam 5)) :
    (sixNodeNodalPolynomial lam).eval h < 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval h =
      (h - lam 0) * (h - lam 1) * (h - lam 2) *
        (h - lam 3) * (h - lam 4) * (h - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < h - lam 0 := sub_pos.mpr
    (lt_trans (lt_trans (lt_trans (lt_trans h01 h12) h23) h34) hh.1)
  have h1 : 0 < h - lam 1 :=
    sub_pos.mpr (lt_trans (lt_trans (lt_trans h12 h23) h34) hh.1)
  have h2 : 0 < h - lam 2 :=
    sub_pos.mpr (lt_trans (lt_trans h23 h34) hh.1)
  have h3 : 0 < h - lam 3 := sub_pos.mpr (lt_trans h34 hh.1)
  have h4 : 0 < h - lam 4 := sub_pos.mpr hh.1
  have h5 : h - lam 5 < 0 := sub_neg.mpr hh.2
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (mul_pos (mul_pos h0 h1) h2) h3) h4) h5

/-- The even-degree nodal polynomial is positive to the left of all six
nodes. -/
theorem sixNodeNodalPolynomial_pos_below
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h < lam 0) :
    0 < (sixNodeNodalPolynomial lam).eval h := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval h =
      (h - lam 0) * (h - lam 1) * (h - lam 2) *
        (h - lam 3) * (h - lam 4) * (h - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : h - lam 0 < 0 := sub_neg.mpr hh
  have h1 : h - lam 1 < 0 := sub_neg.mpr (lt_trans hh h01)
  have h2 : h - lam 2 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans hh h01) h12)
  have h3 : h - lam 3 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans (lt_trans hh h01) h12) h23)
  have h4 : h - lam 4 < 0 := sub_neg.mpr
    (lt_trans (lt_trans (lt_trans (lt_trans hh h01) h12) h23) h34)
  have h5 : h - lam 5 < 0 := sub_neg.mpr
    (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans hh h01) h12) h23) h34) h45)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0 h1) h2) h3) h4) h5

/-- The even-degree nodal polynomial is positive to the right of all six
nodes. -/
theorem sixNodeNodalPolynomial_pos_above
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : lam 5 < h) :
    0 < (sixNodeNodalPolynomial lam).eval h := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval h =
      (h - lam 0) * (h - lam 1) * (h - lam 2) *
        (h - lam 3) * (h - lam 4) * (h - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < h - lam 0 := sub_pos.mpr
    (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans h01 h12) h23) h34) h45) hh)
  have h1 : 0 < h - lam 1 := sub_pos.mpr
    (lt_trans (lt_trans (lt_trans (lt_trans h12 h23) h34) h45) hh)
  have h2 : 0 < h - lam 2 :=
    sub_pos.mpr (lt_trans (lt_trans (lt_trans h23 h34) h45) hh)
  have h3 : 0 < h - lam 3 :=
    sub_pos.mpr (lt_trans (lt_trans h34 h45) hh)
  have h4 : 0 < h - lam 4 := sub_pos.mpr (lt_trans h45 hh)
  have h5 : 0 < h - lam 5 := sub_pos.mpr hh
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 h1) h2) h3) h4) h5

/-- A negative value of a strictly ordered six-node nodal polynomial lies
in exactly one of its three negative lobes. -/
theorem sixNode_mem_negativeLobes_of_nodal_eval_neg
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hD : (sixNodeNodalPolynomial lam).eval h < 0) :
    h ∈ Ioo (lam 0) (lam 1) ∨
      h ∈ Ioo (lam 2) (lam 3) ∨
        h ∈ Ioo (lam 4) (lam 5) := by
  rcases lt_trichotomy h (lam 0) with hbelow | heq0 | h0
  · exfalso
    linarith [sixNodeNodalPolynomial_pos_below hord hbelow]
  · exfalso
    subst h
    simpa using hD
  · rcases lt_trichotomy h (lam 1) with h1 | heq1 | habove1
    · exact Or.inl ⟨h0, h1⟩
    · exfalso
      subst h
      simpa using hD
    · rcases lt_trichotomy h (lam 2) with h2 | heq2 | habove2
      · exfalso
        linarith [sixNodeNodalPolynomial_pos_on_one_two hord ⟨habove1, h2⟩]
      · exfalso
        subst h
        simpa using hD
      · rcases lt_trichotomy h (lam 3) with h3 | heq3 | habove3
        · exact Or.inr (Or.inl ⟨habove2, h3⟩)
        · exfalso
          subst h
          simpa using hD
        · rcases lt_trichotomy h (lam 4) with h4 | heq4 | habove4
          · exfalso
            linarith [sixNodeNodalPolynomial_pos_on_three_four hord
              ⟨habove3, h4⟩]
          · exfalso
            subst h
            simpa using hD
          · rcases lt_trichotomy h (lam 5) with h5 | heq5 | habove5
            · exact Or.inr (Or.inr ⟨habove4, h5⟩)
            · exfalso
              subst h
              simpa using hD
            · exfalso
              linarith [sixNodeNodalPolynomial_pos_above hord habove5]

/-- In the left negative lobe, the first Lagrange cardinal is positive. -/
theorem sixNodeLagrangeCoeff_zero_pos_of_leftLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 0) (lam 1)) :
    0 < sixNodeLagrangeCoeff lam h 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hh2 : h < lam 2 := lt_trans hh.2 h12
  have hh3 : h < lam 3 := lt_trans hh2 h23
  have hh4 : h < lam 4 := lt_trans hh3 h34
  have hh5 : h < lam 5 := lt_trans hh4 h45
  have hp1 : 0 < (lam 0 - lam 1)⁻¹ * (h - lam 1) :=
    mul_pos_of_neg_of_neg (inv_lt_zero.mpr (sub_neg.mpr h01))
      (sub_neg.mpr hh.2)
  have hp2 : 0 < (lam 0 - lam 2)⁻¹ * (h - lam 2) :=
    mul_pos_of_neg_of_neg
      (inv_lt_zero.mpr (sub_neg.mpr (lt_trans h01 h12)))
      (sub_neg.mpr hh2)
  have hp3 : 0 < (lam 0 - lam 3)⁻¹ * (h - lam 3) :=
    mul_pos_of_neg_of_neg
      (inv_lt_zero.mpr (sub_neg.mpr (lt_trans (lt_trans h01 h12) h23)))
      (sub_neg.mpr hh3)
  have hp4 : 0 < (lam 0 - lam 4)⁻¹ * (h - lam 4) :=
    mul_pos_of_neg_of_neg
      (inv_lt_zero.mpr
        (sub_neg.mpr (lt_trans (lt_trans (lt_trans h01 h12) h23) h34)))
      (sub_neg.mpr hh4)
  have hp5 : 0 < (lam 0 - lam 5)⁻¹ * (h - lam 5) :=
    mul_pos_of_neg_of_neg
      (inv_lt_zero.mpr (sub_neg.mpr
        (lt_trans (lt_trans (lt_trans (lt_trans h01 h12) h23) h34) h45)))
      (sub_neg.mpr hh5)
  have hs : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
  simp [sixNodeLagrangeCoeff, Lagrange.basis, hs,
    Lagrange.basisDivisor]
  exact mul_pos hp1 (mul_pos hp2 (mul_pos hp3 (mul_pos hp4 hp5)))

/-- The negative cardinals in the left lobe occur exactly among the two
moving upper endpoints, zero-based indices `2` and `4`. -/
theorem sixNodeLagrangeCoeff_negative_index_of_leftLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 0) (lam 1)) (i : Fin 6)
    (hneg : sixNodeLagrangeCoeff lam h i < 0) :
    i = 2 ∨ i = 4 := by
  have hD := sixNodeNodalPolynomial_neg_on_leftLobe hord hh
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  fin_cases i <;> simp only [Fin.isValue] at hneg ⊢
  · exfalso
    exact (not_lt_of_ge (sixNodeLagrangeCoeff_zero_pos_of_leftLobe
      ⟨h01, h12, h23, h34, h45⟩ hh).le) hneg
  · exfalso
    change sixNodeLagrangeCoeff lam h (1 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 1
      (ne_of_lt hh.2)] at hneg
    have hc := sixNodeNodalWeight_one_pos
      ⟨h01, h12, h23, h34, h45⟩
    have hx : (h - lam 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hh.2)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 1 * (h - lam 1)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
    linarith
  · exact Or.inl rfl
  · exfalso
    have hh3 : h < lam 3 := lt_trans (lt_trans hh.2 h12) h23
    change sixNodeLagrangeCoeff lam h (3 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 3 (ne_of_lt hh3)] at hneg
    have hc := sixNodeNodalWeight_three_pos
      ⟨h01, h12, h23, h34, h45⟩
    have hx : (h - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hh3)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 3 * (h - lam 3)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
    linarith
  · exact Or.inr rfl
  · exfalso
    have hh5 : h < lam 5 :=
      lt_trans (lt_trans (lt_trans (lt_trans hh.2 h12) h23) h34) h45
    change sixNodeLagrangeCoeff lam h (5 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 5 (ne_of_lt hh5)] at hneg
    have hc := sixNodeNodalWeight_five_pos
      ⟨h01, h12, h23, h34, h45⟩
    have hx : (h - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hh5)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 5 * (h - lam 5)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
    linarith

/-- The negative cardinals in the middle lobe occur exactly among
zero-based indices `1` and `4`. -/
theorem sixNodeLagrangeCoeff_negative_index_of_middleLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 2) (lam 3)) (i : Fin 6)
    (hneg : sixNodeLagrangeCoeff lam h i < 0) :
    i = 1 ∨ i = 4 := by
  have hD := sixNodeNodalPolynomial_neg_on_middleLobe hord hh
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  fin_cases i <;> simp only [Fin.isValue] at hneg ⊢
  · exfalso
    have hh0 : lam 0 < h := lt_trans (lt_trans h01 h12) hh.1
    change sixNodeLagrangeCoeff lam h (0 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 0 (ne_of_gt hh0)] at hneg
    have hc := sixNodeNodalWeight_zero_neg
      ⟨h01, h12, h23, h34, h45⟩
    have hx : 0 < (h - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr hh0)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 0 * (h - lam 0)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_neg_of_pos hc hx)
    linarith
  · exact Or.inl rfl
  · exfalso
    change sixNodeLagrangeCoeff lam h (2 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 2 (ne_of_gt hh.1)] at hneg
    have hc := sixNodeNodalWeight_two_neg
      ⟨h01, h12, h23, h34, h45⟩
    have hx : 0 < (h - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr hh.1)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 2 * (h - lam 2)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_neg_of_pos hc hx)
    linarith
  · exfalso
    change sixNodeLagrangeCoeff lam h (3 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 3 (ne_of_lt hh.2)] at hneg
    have hc := sixNodeNodalWeight_three_pos
      ⟨h01, h12, h23, h34, h45⟩
    have hx : (h - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hh.2)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 3 * (h - lam 3)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
    linarith
  · exact Or.inr rfl
  · exfalso
    have hh5 : h < lam 5 := lt_trans (lt_trans hh.2 h34) h45
    change sixNodeLagrangeCoeff lam h (5 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 5 (ne_of_lt hh5)] at hneg
    have hc := sixNodeNodalWeight_five_pos
      ⟨h01, h12, h23, h34, h45⟩
    have hx : (h - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hh5)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 5 * (h - lam 5)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
    linarith

/-- The negative cardinals in the right lobe occur exactly among
zero-based indices `1` and `3`. -/
theorem sixNodeLagrangeCoeff_negative_index_of_rightLobe
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {h : ℝ} (hh : h ∈ Ioo (lam 4) (lam 5)) (i : Fin 6)
    (hneg : sixNodeLagrangeCoeff lam h i < 0) :
    i = 1 ∨ i = 3 := by
  have hD := sixNodeNodalPolynomial_neg_on_rightLobe hord hh
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  fin_cases i <;> simp only [Fin.isValue] at hneg ⊢
  · exfalso
    have hh0 : lam 0 < h :=
      lt_trans (lt_trans (lt_trans (lt_trans h01 h12) h23) h34) hh.1
    change sixNodeLagrangeCoeff lam h (0 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 0 (ne_of_gt hh0)] at hneg
    have hc := sixNodeNodalWeight_zero_neg
      ⟨h01, h12, h23, h34, h45⟩
    have hx : 0 < (h - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr hh0)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 0 * (h - lam 0)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_neg_of_pos hc hx)
    linarith
  · exact Or.inl rfl
  · exfalso
    have hh2 : lam 2 < h := lt_trans (lt_trans h23 h34) hh.1
    change sixNodeLagrangeCoeff lam h (2 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 2 (ne_of_gt hh2)] at hneg
    have hc := sixNodeNodalWeight_two_neg
      ⟨h01, h12, h23, h34, h45⟩
    have hx : 0 < (h - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr hh2)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 2 * (h - lam 2)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_neg_of_pos hc hx)
    linarith
  · exact Or.inr rfl
  · exfalso
    change sixNodeLagrangeCoeff lam h (4 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 4 (ne_of_gt hh.1)] at hneg
    have hc := sixNodeNodalWeight_four_neg
      ⟨h01, h12, h23, h34, h45⟩
    have hx : 0 < (h - lam 4)⁻¹ := inv_pos.mpr (sub_pos.mpr hh.1)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 4 * (h - lam 4)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_neg_of_pos hc hx)
    linarith
  · exfalso
    change sixNodeLagrangeCoeff lam h (5 : Fin 6) < 0 at hneg
    rw [sixNodeLagrangeCoeff_eq_nodal_eval_mul 5 (ne_of_lt hh.2)] at hneg
    have hc := sixNodeNodalWeight_five_pos
      ⟨h01, h12, h23, h34, h45⟩
    have hx : (h - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hh.2)
    have hp : 0 < (sixNodeNodalPolynomial lam).eval h *
        (sixNodeNodalWeight lam 5 * (h - lam 5)⁻¹) :=
      mul_pos_of_neg_of_neg hD (mul_neg_of_pos_of_neg hc hx)
    linarith

/-- Direct-cocycle form of the three cluster alternatives in the six-node estimates.
The alternatives are zero-based: left lobe gives faces `2` or `4`, middle
lobe gives `1` or `4`, and right lobe gives `1` or `3`. -/
theorem sixNode_neutral_cluster_lobe_alternatives
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w Filter.atTop
      (orderedCompletionRetraction hlam data hcard)) :
    (lam external ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 0)
        (orderedCompletionSpectrum hlam data hcard 1) ∧
      (w 2 = 0 ∨ w 4 = 0)) ∨
    (lam external ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 2)
        (orderedCompletionSpectrum hlam data hcard 3) ∧
      (w 1 = 0 ∨ w 4 = 0)) ∨
    (lam external ∈ Ioo
        (orderedCompletionSpectrum hlam data hcard 4)
        (orderedCompletionSpectrum hlam data hcard 5) ∧
      (w 1 = 0 ∨ w 3 = 0)) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  have hmono := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hDeq := data.ordered_sixNode_nodal_eval_neutral
    hlam hcard hneutral
  have hDneg : (sixNodeNodalPolynomial mu).eval (lam external) < 0 := by
    rw [show (sixNodeNodalPolynomial mu).eval (lam external) =
      -2 * data.energy by simpa [mu] using hDeq]
    linarith [data.energy_pos]
  have hlobes := sixNode_mem_negativeLobes_of_nodal_eval_neg hord hDneg
  obtain ⟨j, hzero, hneg⟩ :=
    exists_zero_orderedCompletion_of_negative_lagrangeCoeff_of_neutral
      hlam hblock hnonzero data hcard hneutral hw
  have hneg' : sixNodeLagrangeCoeff mu (lam external) j < 0 := by
    simpa [mu] using hneg
  rcases hlobes with hleft | hmiddle | hright
  · rcases sixNodeLagrangeCoeff_negative_index_of_leftLobe
      hord hleft j hneg' with hj | hj
    · subst j
      exact Or.inl ⟨by simpa [mu] using hleft, Or.inl hzero⟩
    · subst j
      exact Or.inl ⟨by simpa [mu] using hleft, Or.inr hzero⟩
  · rcases sixNodeLagrangeCoeff_negative_index_of_middleLobe
      hord hmiddle j hneg' with hj | hj
    · subst j
      exact Or.inr (Or.inl ⟨by simpa [mu] using hmiddle, Or.inl hzero⟩)
    · subst j
      exact Or.inr (Or.inl ⟨by simpa [mu] using hmiddle, Or.inr hzero⟩)
  · rcases sixNodeLagrangeCoeff_negative_index_of_rightLobe
      hord hright j hneg' with hj | hj
    · subst j
      exact Or.inr (Or.inr ⟨by simpa [mu] using hright, Or.inl hzero⟩)
    · subst j
      exact Or.inr (Or.inr ⟨by simpa [mu] using hright, Or.inr hzero⟩)

end

end ProofProject
