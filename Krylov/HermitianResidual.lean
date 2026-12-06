module
public import Mathlib

/-!
# Minimum residual polynomials on a real spectrum

The spectral weights are the squared norms of the orthogonal projections
of the current unit residual. All minimisations use ordinary polynomials
of degree at most the restart length, with value one at the origin.
-/
@[expose] public section
noncomputable section

open Polynomial
open scoped BigOperators

namespace ForsytheKrylov.Hermitian

variable {ι : Type*} [Fintype ι]

def admissible (s : ℕ) (p : ℝ[X]) : Prop := p.eval 0 = 1 ∧ p.natDegree ≤ s

def energy (node w : ι → ℝ) (p : ℝ[X]) : ℝ :=
  ∑ i, w i * p.eval (node i) ^ 2

def minimizes (s : ℕ) (node w : ι → ℝ) (p : ℝ[X]) : Prop :=
  admissible s p ∧ ∀ q, admissible s q → energy node w p ≤ energy node w q

theorem energy_nonneg {node w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ℝ[X]) :
    0 ≤ energy node w p := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

private theorem support_annihilator {s : ℕ} {node w : ι → ℝ}
    (S : Finset ℝ) (h0 : ∀ x ∈ S, x ≠ 0)
    (hS : ∀ i, w i ≠ 0 → node i ∈ S) (hs : S.card ≤ s) :
    ∃ q, admissible s q ∧ energy node w q = 0 := by
  classical
  let q : ℝ[X] := ∏ x ∈ S, (1 - C x⁻¹ * X)
  have hd : q.natDegree ≤ S.card := by
    calc
      q.natDegree ≤ ∑ x ∈ S, (1 - C x⁻¹ * X : ℝ[X]).natDegree := natDegree_prod_le S _
      _ ≤ ∑ _x ∈ S, 1 := by
        apply Finset.sum_le_sum
        intro x hx
        exact (natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans (by simp)))
      _ = S.card := by simp
  have ha : admissible s q := ⟨by simp [q, eval_prod], hd.trans hs⟩
  have hz : energy node w q = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : w i = 0
    · simp [h]
    have hiS := hS i h
    have he : q.eval (node i) = 0 := by
      simp only [q, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      exact Finset.prod_eq_zero hiS (by simp [h0 _ hiS])
    simp [he]
  exact ⟨q, ha, hz⟩

/-- On a nonsingular Hermitian spectrum, grade at most the restart length
gives zero minimum energy at the very next restart. Nodes outside the support
may have arbitrary real values. -/
theorem terminates_of_grade_le {s : ℕ} {node w : ι → ℝ} {p : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (S : Finset ℝ) (h0 : ∀ x ∈ S, x ≠ 0)
    (hS : ∀ i, w i ≠ 0 → node i ∈ S) (hs : S.card ≤ s)
    (hp : minimizes s node w p) : energy node w p = 0 := by
  obtain ⟨q, ha, hz⟩ := support_annihilator S h0 hS hs
  exact le_antisymm ((hp.2 q ha).trans hz.le) (energy_nonneg hw _)

/-- A positive uniform lower bound for the squared minimum residual norm
precludes concentration on at most s nonzero eigenvalues along any
subsequence. The set S may have repeated eigenspaces represented by the
same eigenvalue, since only distinct node values contribute to its size. -/
theorem limiting_grade {s : ℕ} {node : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    {w' : ι → ℝ} {seq : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ k, c ≤ energy node (w k) (p k))
    (hmin : ∀ k, minimizes s node (w k) (p k))
    (hlim : ∀ i, Filter.Tendsto (fun j ↦ w (seq j) i) Filter.atTop (nhds (w' i)))
    (S : Finset ℝ) (h0 : ∀ x ∈ S, x ≠ 0) (hS : ∀ i, w' i ≠ 0 → node i ∈ S) :
    s+1 ≤ S.card := by
  by_contra! hs
  obtain ⟨q, ha, hz⟩ := support_annihilator S h0 hS (by omega : S.card ≤ s)
  have ht : Filter.Tendsto (fun j ↦ energy node (w (seq j)) q)
      Filter.atTop (nhds (energy node w' q)) :=
    tendsto_finsetSum _ (fun i _ ↦ (hlim i).mul_const _)
  have hle : c ≤ energy node w' q := ge_of_tendsto ht <|
    Filter.Eventually.of_forall fun j ↦ (hlower (seq j)).trans ((hmin _).2 q ha)
  linarith

/-- The explicit quadratic trial polynomial bounds the squared one-cycle norm
ratio by a constant strictly below one, uniformly over the unit simplex. -/
theorem quadratic_contraction {s : ℕ} {node w : ι → ℝ} {p : ℝ[X]} {a b : ℝ}
    (hs : 2 ≤ s) (ha : 0 < a) (hab : a ≤ b)
    (hnodes : ∀ i, a ≤ |node i| ∧ |node i| ≤ b)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hp : minimizes s node w p) :
    energy node w p ≤ ((b^2-a^2)/(b^2+a^2))^2 ∧
      ((b^2-a^2)/(b^2+a^2))^2 < 1 := by
  have hd : 0 < b^2+a^2 := by positivity
  have hb : 0 ≤ b := ha.le.trans hab
  have hrat : 0 ≤ (b^2-a^2)/(b^2+a^2) := div_nonneg (by nlinarith) hd.le
  have hratLt : (b^2-a^2)/(b^2+a^2) < 1 := (div_lt_one hd).2 (by nlinarith)
  refine ⟨?_, by nlinarith⟩
  let q : ℝ[X] := 1 - C (2/(b^2+a^2)) * X^2
  have hq : admissible s q := by
    refine ⟨by simp [q], ?_⟩
    exact ((natDegree_sub_le _ _).trans (max_le (by simp)
      (natDegree_C_mul_X_pow_le _ 2))).trans hs
  refine (hp.2 q hq).trans ?_
  calc
    energy node w q ≤ ∑ i, w i * ((b^2-a^2)/(b^2+a^2))^2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hlo : a^2 ≤ (node i)^2 := by
        simpa using pow_le_pow_left₀ ha.le (hnodes i).1 2
      have hhi : (node i)^2 ≤ b^2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hnodes i).2 2
      have hL : -((b^2-a^2)/(b^2+a^2)) ≤ q.eval (node i) := by
        simp [q]
        field_simp
        nlinarith
      have hU : q.eval (node i) ≤ (b^2-a^2)/(b^2+a^2) := by
        simp [q]
        field_simp
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hU) (by linarith :
        0 ≤ (b^2-a^2)/(b^2+a^2) + q.eval (node i))]
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- First variation of the least-squares objective, including minimisers with
zero energy and singular moment matrices. -/
theorem orthogonality {s : ℕ} {node w : ι → ℝ} {p v : ℝ[X]}
    (hp : minimizes s node w p) (hv0 : v.eval 0 = 0) (hv : v.natDegree ≤ s) :
    ∑ i, w i * p.eval (node i) * v.eval (node i) = 0 := by
  let m := ∑ i, w i * p.eval (node i) * v.eval (node i)
  have hquad (t : ℝ) : 0 ≤ energy node w v * (t*t) + (2*m)*t + 0 := by
    have ha : admissible s (p + C t * v) :=
      ⟨by simp [hp.1.1, hv0], natDegree_add_le_of_degree_le hp.1.2
        ((natDegree_C_mul_le _ _).trans hv)⟩
    have h := hp.2 _ ha
    have hexp : energy node w (p + C t * v) =
        energy node w p + energy node w v * (t*t) + (2*m)*t := by
      simp only [energy, m, eval_add, eval_mul, eval_C, Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hexp] at h
    linarith
  have h := discrim_le_zero hquad
  simp only [discrim, mul_zero, sub_zero] at h
  change m = 0
  nlinarith [sq_nonneg m]

/-- First and second moments of the product of successive residual polynomials, and the resulting
variance identity. -/
theorem variance_identity {s : ℕ} {node w : ι → ℝ} {p q : ℝ[X]}
    (h1 : ∑ i, w i = 1) (hp : minimizes s node w p)
    (hq : admissible s q) (hP : energy node w p ≠ 0) :
    let H := energy node w p
    let w' := fun i ↦ w i * (p.eval (node i))^2 / H
    let H' := energy node w' q
    let Q := fun i ↦ p.eval (node i) * q.eval (node i)
    (∑ i, w i * Q i) = H ∧ (∑ i, w i * Q i ^ 2) = H * H' ∧
      (∑ i, w i * (Q i - H')^2) = H' * (H' - H) := by
  intro H w' H' Q
  have horth := orthogonality (v := q-p) hp (by simp [hp.1.1, hq.1])
    ((natDegree_sub_le _ _).trans (max_le hq.2 hp.1.2))
  have hmean : (∑ i, w i * Q i) = H := by
    apply sub_eq_zero.mp
    rw [show H = ∑ i, w i * p.eval (node i)^2 from rfl, ← Finset.sum_sub_distrib]
    convert horth using 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [Q]
    ring
  have hsecond : (∑ i, w i * Q i ^ 2) = H * H' := by
    simp only [H', energy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [Q, w', H]
    field_simp
  refine ⟨hmean, hsecond, ?_⟩
  calc
    _ = (∑ i, w i * Q i ^ 2) - 2*H'*(∑ i, w i * Q i) +
          H'^2 * (∑ i, w i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hmean, hsecond, h1]; ring

/-- The squared one-cycle norm ratios in a nonterminating iteration increase
to a positive limit no larger than one. -/
theorem energy_limit {s : ℕ} {node : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hw : ∀ k i, 0 ≤ w k i) (h1 : ∀ k, ∑ i, w k i = 1)
    (hmin : ∀ k, minimizes s node (w k) (p k))
    (hpos : ∀ k, 0 < energy node (w k) (p k))
    (hstep : ∀ k i, w (k+1) i =
      w k i * ((p k).eval (node i))^2 / energy node (w k) (p k)) :
    let H := fun k ↦ energy node (w k) (p k)
    Monotone H ∧ ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ Filter.Tendsto H Filter.atTop (nhds h) := by
  intro H
  have hu (k : ℕ) : H k ≤ 1 := by
    have h := (hmin k).2 1 ⟨by simp, by simp⟩
    simpa [H, energy, h1] using h
  have hm : Monotone H := by
    apply monotone_nat_of_le_succ
    intro k
    have hvar := (variance_identity (h1 k) (hmin k) (hmin (k+1)).1 (hpos k).ne').2.2
    have hw' : (fun i ↦ w k i * ((p k).eval (node i))^2 / energy node (w k) (p k)) =
        w (k+1) := funext fun i ↦ (hstep k i).symm
    rw [hw'] at hvar
    have hnon := hvar ▸ (Finset.sum_nonneg (fun i _ ↦
      mul_nonneg (hw k i) (sq_nonneg _)) : 0 ≤ ∑ i, w k i *
        ((p k).eval (node i)*(p (k+1)).eval (node i) - energy node (w (k+1)) (p (k+1)))^2)
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (hpos (k+1))).mp hnon)
  have hb : BddAbove (Set.range H) := ⟨1, by rintro y ⟨k, rfl⟩; exact hu k⟩
  refine ⟨hm, ⨆ k, H k, (hpos 0).trans_le (le_ciSup hb 0), ciSup_le hu, ?_⟩
  exact tendsto_atTop_ciSup hm hb

end ForsytheKrylov.Hermitian
