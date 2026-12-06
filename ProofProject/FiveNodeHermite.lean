module

public import Mathlib

@[expose] public section


/-!
# Confluent Hermite interpolation for a five-node completion face

The completion has four simple roots and one double root.  This file builds
the six cardinal polynomials (four value cards at the simple roots, one value
card and one derivative card at the double root), proves their cardinal
table, and derives degree-at-most-five Hermite interpolation.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- The degree-four nodal polynomial of the simple roots. -/
def fiveNodeHermiteNodal (roots : Fin 4 → ℝ) : Polynomial ℝ :=
  Lagrange.nodal Finset.univ roots

/-- The degree-six completion polynomial with a double root at `c`. -/
def fiveNodeHermiteCompletion
    (roots : Fin 4 → ℝ) (c : ℝ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C c) ^ 2 * fiveNodeHermiteNodal roots

/-- The normalized degree-four polynomial which is one at `c` and zero at
the four simple roots. -/
def fiveNodeHermiteBaseCardinal
    (roots : Fin 4 → ℝ) (c : ℝ) : Polynomial ℝ :=
  Polynomial.C ((fiveNodeHermiteNodal roots).eval c)⁻¹ *
    fiveNodeHermiteNodal roots

/-- The cardinal for the derivative datum at the double root. -/
def fiveNodeHermiteDerivativeCardinal
    (roots : Fin 4 → ℝ) (c : ℝ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C c) *
    fiveNodeHermiteBaseCardinal roots c

/-- The cardinal for the value datum at the double root. -/
def fiveNodeHermiteValueCardinal
    (roots : Fin 4 → ℝ) (c : ℝ) : Polynomial ℝ :=
  fiveNodeHermiteBaseCardinal roots c -
    Polynomial.C
        ((fiveNodeHermiteBaseCardinal roots c).derivative.eval c) *
      fiveNodeHermiteDerivativeCardinal roots c

/-- The value cardinal at a simple root.  The squared factor supplies a
double zero at `c`; the Lagrange factor supplies the simple-root values. -/
def fiveNodeHermiteSimpleCardinal
    (roots : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) : Polynomial ℝ :=
  Polynomial.C (((roots i - c) ^ 2)⁻¹) *
    ((Polynomial.X - Polynomial.C c) ^ 2 *
      Lagrange.basis Finset.univ roots i)

@[simp]
theorem fiveNodeHermiteCompletion_eval
    (roots : Fin 4 → ℝ) (c t : ℝ) :
    (fiveNodeHermiteCompletion roots c).eval t =
      (t - c) ^ 2 * (fiveNodeHermiteNodal roots).eval t := by
  simp [fiveNodeHermiteCompletion]

theorem fiveNodeHermiteSimpleCardinal_eval_formula
    (roots : Fin 4 → ℝ) (c t : ℝ) (i : Fin 4) :
    (fiveNodeHermiteSimpleCardinal roots c i).eval t =
      ((t - c) ^ 2 / (roots i - c) ^ 2) *
        (Lagrange.basis Finset.univ roots i).eval t := by
  simp [fiveNodeHermiteSimpleCardinal]
  ring

theorem fiveNodeHermiteDerivativeCardinal_eval
    (roots : Fin 4 → ℝ) (c t : ℝ) :
    (fiveNodeHermiteDerivativeCardinal roots c).eval t =
      (t - c) * (fiveNodeHermiteNodal roots).eval t /
        (fiveNodeHermiteNodal roots).eval c := by
  simp [fiveNodeHermiteDerivativeCardinal, fiveNodeHermiteBaseCardinal]
  ring

theorem fiveNodeHermiteBaseCardinal_derivative_eval
    (roots : Fin 4 → ℝ) (c : ℝ) :
    (fiveNodeHermiteBaseCardinal roots c).derivative.eval c =
      (fiveNodeHermiteNodal roots).derivative.eval c /
        (fiveNodeHermiteNodal roots).eval c := by
  simp [fiveNodeHermiteBaseCardinal, Polynomial.derivative_mul]
  ring

theorem fiveNodeHermiteValueCardinal_eval_formula
    (roots : Fin 4 → ℝ) (c t : ℝ) :
    (fiveNodeHermiteValueCardinal roots c).eval t =
      (1 - (t - c) * (fiveNodeHermiteNodal roots).derivative.eval c /
          (fiveNodeHermiteNodal roots).eval c) *
        ((fiveNodeHermiteNodal roots).eval t /
          (fiveNodeHermiteNodal roots).eval c) := by
  simp [fiveNodeHermiteValueCardinal, fiveNodeHermiteBaseCardinal,
    fiveNodeHermiteDerivativeCardinal_eval]
  ring

theorem fiveNodeHermiteNodal_eval_ne_zero
    {roots : Fin 4 → ℝ} {c : ℝ}
    (hsep : ∀ i, c ≠ roots i) :
    (fiveNodeHermiteNodal roots).eval c ≠ 0 := by
  unfold fiveNodeHermiteNodal
  exact Lagrange.eval_nodal_not_at_node fun i _ ↦ hsep i

/-- A degree-at-most-five polynomial with four distinct simple zeros and a
double zero at a fifth point is zero. -/
theorem polynomial_eq_zero_of_four_simple_roots_and_double_root
    {roots : Fin 4 → ℝ} {c : ℝ} (hroots : Function.Injective roots)
    (hsep : ∀ i, c ≠ roots i) {p : Polynomial ℝ}
    (hpdeg : p.natDegree < 6)
    (hproots : ∀ i, p.eval (roots i) = 0)
    (hpc : p.eval c = 0) (hpdc : p.derivative.eval c = 0) :
    p = 0 := by
  let q := p /ₘ (Polynomial.X - Polynomial.C c)
  have hfactor : (Polynomial.X - Polynomial.C c) * q = p := by
    exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hpc
  have hqc : q.eval c = 0 := by
    have h := congrArg (fun f : Polynomial ℝ ↦ f.derivative.eval c) hfactor
    simpa [Polynomial.derivative_mul] using h.trans hpdc
  have hqroots (i : Fin 4) : q.eval (roots i) = 0 := by
    have h := congrArg (fun f : Polynomial ℝ ↦ f.eval (roots i)) hfactor
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hproots i] at h
    exact (mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr (hsep i).symm)
  have hqdeg : q.natDegree < 5 := by
    dsimp [q]
    rw [Polynomial.natDegree_divByMonic p (Polynomial.monic_X_sub_C c),
      Polynomial.natDegree_X_sub_C]
    omega
  let nodes : Unit ⊕ Fin 4 → ℝ :=
    Sum.elim (fun _ : Unit ↦ c) roots
  have hconst : Function.Injective (fun _ : Unit ↦ c) := by
    intro a b _
    exact Subsingleton.elim a b
  have hnodes : Function.Injective nodes := by
    exact hconst.sumElim hroots fun _ i h ↦ hsep i h
  have hqzero : q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hnodes
    · intro i
      cases i with
      | inl u => simpa [nodes] using hqc
      | inr j => simpa [nodes] using hqroots j
    · simpa using hqdeg
  rw [← hfactor, hqzero, mul_zero]

theorem fiveNodeHermiteSimpleCardinal_eval_self
    {roots : Fin 4 → ℝ} {c : ℝ} (hroots : Function.Injective roots)
    (hsep : ∀ i, c ≠ roots i) (i : Fin 4) :
    (fiveNodeHermiteSimpleCardinal roots c i).eval (roots i) = 1 := by
  unfold fiveNodeHermiteSimpleCardinal
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C,
    Lagrange.eval_basis_self hroots.injOn (Finset.mem_univ i)]
  field_simp [sub_ne_zero.mpr (hsep i).symm]

theorem fiveNodeHermiteSimpleCardinal_eval_other
    {roots : Fin 4 → ℝ} {c : ℝ} (i j : Fin 4) (hij : i ≠ j) :
    (fiveNodeHermiteSimpleCardinal roots c i).eval (roots j) = 0 := by
  unfold fiveNodeHermiteSimpleCardinal
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), mul_zero, mul_zero]

@[simp]
theorem fiveNodeHermiteSimpleCardinal_eval_doubleRoot
    (roots : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) :
    (fiveNodeHermiteSimpleCardinal roots c i).eval c = 0 := by
  simp [fiveNodeHermiteSimpleCardinal]

@[simp]
theorem fiveNodeHermiteSimpleCardinal_derivative_eval_doubleRoot
    (roots : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) :
    (fiveNodeHermiteSimpleCardinal roots c i).derivative.eval c = 0 := by
  simp [fiveNodeHermiteSimpleCardinal, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

theorem fiveNodeHermiteBaseCardinal_eval_doubleRoot
    {roots : Fin 4 → ℝ} {c : ℝ}
    (hRc : (fiveNodeHermiteNodal roots).eval c ≠ 0) :
    (fiveNodeHermiteBaseCardinal roots c).eval c = 1 := by
  unfold fiveNodeHermiteBaseCardinal
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ hRc

@[simp]
theorem fiveNodeHermiteBaseCardinal_eval_simpleRoot
    (roots : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) :
    (fiveNodeHermiteBaseCardinal roots c).eval (roots i) = 0 := by
  simp [fiveNodeHermiteBaseCardinal, fiveNodeHermiteNodal,
    Lagrange.eval_nodal_at_node (Finset.mem_univ i)]

theorem fiveNodeHermiteDerivativeCardinal_eval_doubleRoot
    (roots : Fin 4 → ℝ) (c : ℝ) :
    (fiveNodeHermiteDerivativeCardinal roots c).eval c = 0 := by
  simp [fiveNodeHermiteDerivativeCardinal]

theorem fiveNodeHermiteDerivativeCardinal_derivative_eval_doubleRoot
    {roots : Fin 4 → ℝ} {c : ℝ}
    (hRc : (fiveNodeHermiteNodal roots).eval c ≠ 0) :
    (fiveNodeHermiteDerivativeCardinal roots c).derivative.eval c = 1 := by
  simp [fiveNodeHermiteDerivativeCardinal, Polynomial.derivative_mul,
    fiveNodeHermiteBaseCardinal_eval_doubleRoot hRc]

@[simp]
theorem fiveNodeHermiteDerivativeCardinal_eval_simpleRoot
    (roots : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) :
    (fiveNodeHermiteDerivativeCardinal roots c).eval (roots i) = 0 := by
  simp [fiveNodeHermiteDerivativeCardinal]

theorem fiveNodeHermiteValueCardinal_eval_doubleRoot
    {roots : Fin 4 → ℝ} {c : ℝ}
    (hRc : (fiveNodeHermiteNodal roots).eval c ≠ 0) :
    (fiveNodeHermiteValueCardinal roots c).eval c = 1 := by
  simp [fiveNodeHermiteValueCardinal,
    fiveNodeHermiteBaseCardinal_eval_doubleRoot hRc,
    fiveNodeHermiteDerivativeCardinal_eval_doubleRoot]

theorem fiveNodeHermiteValueCardinal_derivative_eval_doubleRoot
    {roots : Fin 4 → ℝ} {c : ℝ}
    (hRc : (fiveNodeHermiteNodal roots).eval c ≠ 0) :
    (fiveNodeHermiteValueCardinal roots c).derivative.eval c = 0 := by
  simp [fiveNodeHermiteValueCardinal, Polynomial.derivative_mul,
    fiveNodeHermiteDerivativeCardinal_derivative_eval_doubleRoot hRc]

@[simp]
theorem fiveNodeHermiteValueCardinal_eval_simpleRoot
    (roots : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) :
    (fiveNodeHermiteValueCardinal roots c).eval (roots i) = 0 := by
  simp [fiveNodeHermiteValueCardinal]

theorem fiveNodeHermiteSimpleCardinal_natDegree_le_five
    {roots : Fin 4 → ℝ} {c : ℝ} (hroots : Function.Injective roots)
    (i : Fin 4) :
    (fiveNodeHermiteSimpleCardinal roots c i).natDegree ≤ 5 := by
  unfold fiveNodeHermiteSimpleCardinal
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
    Lagrange.natDegree_basis hroots.injOn (Finset.mem_univ i)]
  norm_num

theorem fiveNodeHermiteBaseCardinal_natDegree_le_four
    (roots : Fin 4 → ℝ) (c : ℝ) :
    (fiveNodeHermiteBaseCardinal roots c).natDegree ≤ 4 := by
  unfold fiveNodeHermiteBaseCardinal fiveNodeHermiteNodal
  exact (Polynomial.natDegree_C_mul_le _ _).trans_eq
    (by simp [Lagrange.natDegree_nodal])

theorem fiveNodeHermiteDerivativeCardinal_natDegree_le_five
    (roots : Fin 4 → ℝ) (c : ℝ) :
    (fiveNodeHermiteDerivativeCardinal roots c).natDegree ≤ 5 := by
  unfold fiveNodeHermiteDerivativeCardinal
  calc
    _ ≤ (Polynomial.X - Polynomial.C c).natDegree +
        (fiveNodeHermiteBaseCardinal roots c).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 1 + 4 := Nat.add_le_add
      (by simp)
      (fiveNodeHermiteBaseCardinal_natDegree_le_four roots c)
    _ = 5 := by norm_num

theorem fiveNodeHermiteValueCardinal_natDegree_le_five
    (roots : Fin 4 → ℝ) (c : ℝ) :
    (fiveNodeHermiteValueCardinal roots c).natDegree ≤ 5 := by
  unfold fiveNodeHermiteValueCardinal
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  apply max_le
  · exact (fiveNodeHermiteBaseCardinal_natDegree_le_four roots c).trans (by omega)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (fiveNodeHermiteDerivativeCardinal_natDegree_le_five roots c)

/-- Polynomial form of confluent Hermite interpolation. -/
theorem fiveNode_hermite_interpolation
    {roots : Fin 4 → ℝ} {c : ℝ} (hroots : Function.Injective roots)
    (hsep : ∀ i, c ≠ roots i) {f : Polynomial ℝ}
    (hfdeg : f.degree < (6 : WithBot ℕ)) :
    f =
      (∑ i : Fin 4,
        Polynomial.C (f.eval (roots i)) *
          fiveNodeHermiteSimpleCardinal roots c i) +
      Polynomial.C (f.eval c) * fiveNodeHermiteValueCardinal roots c +
      Polynomial.C (f.derivative.eval c) *
        fiveNodeHermiteDerivativeCardinal roots c := by
  let r : Polynomial ℝ :=
    (∑ i : Fin 4,
      Polynomial.C (f.eval (roots i)) *
        fiveNodeHermiteSimpleCardinal roots c i) +
    Polynomial.C (f.eval c) * fiveNodeHermiteValueCardinal roots c +
    Polynomial.C (f.derivative.eval c) *
      fiveNodeHermiteDerivativeCardinal roots c
  let p := f - r
  have hRc : (fiveNodeHermiteNodal roots).eval c ≠ 0 :=
    fiveNodeHermiteNodal_eval_ne_zero hsep
  have hsumdeg :
      (∑ i : Fin 4,
        Polynomial.C (f.eval (roots i)) *
          fiveNodeHermiteSimpleCardinal roots c i).natDegree ≤ 5 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (fiveNodeHermiteSimpleCardinal_natDegree_le_five hroots i)
  have hrdeg : r.natDegree ≤ 5 := by
    dsimp [r]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le hsumdeg ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (fiveNodeHermiteValueCardinal_natDegree_le_five roots c)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (fiveNodeHermiteDerivativeCardinal_natDegree_le_five roots c)
  have hfdeg' : f.natDegree < 6 := by
    by_cases hf : f = 0
    · simp [hf]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf).mpr hfdeg
  have hpdeg : p.natDegree < 6 := by
    dsimp [p]
    exact (Polynomial.natDegree_sub_le _ _).trans_lt
      (max_lt hfdeg' (hrdeg.trans_lt (by omega)))
  have hproots (j : Fin 4) : p.eval (roots j) = 0 := by
    have hsum :
        (∑ i : Fin 4,
          (Polynomial.C (f.eval (roots i)) *
            fiveNodeHermiteSimpleCardinal roots c i).eval (roots j)) =
          f.eval (roots j) := by
      rw [Finset.sum_eq_single j]
      · simp [fiveNodeHermiteSimpleCardinal_eval_self hroots hsep]
      · intro i _ hij
        simp [fiveNodeHermiteSimpleCardinal_eval_other i j hij]
      · simp
    dsimp [p, r]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Polynomial.eval_finsetSum, hsum]
    simp
  have hpc : p.eval c = 0 := by
    dsimp [p, r]
    simp [Polynomial.eval_finsetSum,
      fiveNodeHermiteValueCardinal_eval_doubleRoot hRc,
      fiveNodeHermiteDerivativeCardinal_eval_doubleRoot]
  have hpdc : p.derivative.eval c = 0 := by
    dsimp [p, r]
    simp [Polynomial.derivative_mul, Polynomial.eval_finsetSum,
      fiveNodeHermiteValueCardinal_derivative_eval_doubleRoot hRc,
      fiveNodeHermiteDerivativeCardinal_derivative_eval_doubleRoot hRc]
  have hpzero := polynomial_eq_zero_of_four_simple_roots_and_double_root
    hroots hsep hpdeg hproots hpc hpdc
  exact sub_eq_zero.mp hpzero

/-- Evaluation form of confluent Hermite interpolation. -/
theorem fiveNode_hermite_eval
    {roots : Fin 4 → ℝ} {c : ℝ} (hroots : Function.Injective roots)
    (hsep : ∀ i, c ≠ roots i) {f : Polynomial ℝ}
    (hfdeg : f.degree < (6 : WithBot ℕ)) (h : ℝ) :
    f.eval h =
      ∑ i : Fin 4, f.eval (roots i) *
        (fiveNodeHermiteSimpleCardinal roots c i).eval h +
      f.eval c * (fiveNodeHermiteValueCardinal roots c).eval h +
      f.derivative.eval c *
        (fiveNodeHermiteDerivativeCardinal roots c).eval h := by
  have hi := congrArg (fun p : Polynomial ℝ ↦ p.eval h)
    (fiveNode_hermite_interpolation hroots hsep hfdeg)
  simpa [Polynomial.eval_finsetSum] using hi

/-- The derivative cardinal evaluated at the neutral node. -/
def fiveNodeHermiteKappa
    (roots : Fin 4 → ℝ) (c h : ℝ) : ℝ :=
  (fiveNodeHermiteDerivativeCardinal roots c).eval h

/-- Under the neutral relation `D(h) = -2 C`, the derivative cardinal has the
explicit coefficient in the five-node estimates. -/
theorem fiveNodeHermiteKappa_eq_of_neutral
    {roots : Fin 4 → ℝ} {c h C : ℝ}
    (hRc : (fiveNodeHermiteNodal roots).eval c ≠ 0)
    (hhc : h ≠ c)
    (hneutral : (fiveNodeHermiteCompletion roots c).eval h = -2 * C) :
    fiveNodeHermiteKappa roots c h =
      2 * C / ((fiveNodeHermiteNodal roots).eval c * (c - h)) := by
  unfold fiveNodeHermiteCompletion at hneutral
  unfold fiveNodeHermiteKappa fiveNodeHermiteDerivativeCardinal
  unfold fiveNodeHermiteBaseCardinal
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_pow] at hneutral ⊢
  have hhc' : h - c ≠ 0 := sub_ne_zero.mpr hhc
  have hch : c - h ≠ 0 := sub_ne_zero.mpr hhc.symm
  field_simp [hRc, hhc', hch] at hneutral ⊢
  nlinarith

end

end ProofProject
