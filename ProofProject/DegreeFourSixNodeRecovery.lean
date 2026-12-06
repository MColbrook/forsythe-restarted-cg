module

public import ProofProject.SixNodeRecovery

@[expose] public section


/-!
# Affine recovery for a degree-four phase on six nodes

The degree-four analogue of the cubic recovery lemma is especially simple:
a six-vector annihilating the first four monomials is a nodal-weight vector
times an affine polynomial. This is the exact algebra behind the recovery
root in the affine nodal identity.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- A vector on six distinct nodes which annihilates degrees zero through
three is the nodal-weight vector multiplied by an affine polynomial.  The
affine slope is exposed as the fourth moment. -/
theorem six_point_annihilator_affine
    {lam v : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hmom : ∀ j : Fin 4,
      ∑ i : Fin 6, v i * lam i ^ (j : ℕ) = 0) :
    ∃ b : ℝ, ∀ i : Fin 6,
      v i = sixNodeNodalWeight lam i *
        ((∑ j : Fin 6, v j * lam j ^ 4) * lam i + b) := by
  let nw : Fin 6 → ℝ := sixNodeNodalWeight lam
  let a : ℝ := ∑ i : Fin 6, v i * lam i ^ 4
  let L₆ : ℝ := ∑ i : Fin 6, nw i * lam i ^ 6
  let b : ℝ := (∑ i : Fin 6, v i * lam i ^ 5) - a * L₆
  let d : Fin 6 → ℝ := fun i ↦
    v i - nw i * (a * lam i + b)
  have hLzero (q : ℕ) (hq : q < 5) :
      ∑ i : Fin 6, nw i * lam i ^ q = 0 := by
    simpa [nw] using lagrange_six_moment_zero hlam hq
  have hLfive : ∑ i : Fin 6, nw i * lam i ^ 5 = 1 := by
    simpa [nw] using lagrange_six_moment_five hlam
  have hform (q : ℕ) :
      (∑ i : Fin 6, d i * lam i ^ q) =
        (∑ i : Fin 6, v i * lam i ^ q) -
          a * (∑ i : Fin 6, nw i * lam i ^ (q + 1)) -
          b * (∑ i : Fin 6, nw i * lam i ^ q) := by
    dsimp [d]
    calc
      (∑ i : Fin 6,
          (v i - nw i * (a * lam i + b)) * lam i ^ q) =
          ∑ i : Fin 6,
            (v i * lam i ^ q - a * (nw i * lam i ^ (q + 1)) -
              b * (nw i * lam i ^ q)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i : Fin 6, v i * lam i ^ q) -
          a * (∑ i : Fin 6, nw i * lam i ^ (q + 1)) -
          b * (∑ i : Fin 6, nw i * lam i ^ q) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.mul_sum]
  have hdMom : ∀ q : Fin 6,
      ∑ i : Fin 6, d i * lam i ^ (q : ℕ) = 0 := by
    intro q
    fin_cases q
    · have hv : (∑ i : Fin 6, v i * lam i ^ 0) = 0 := by
        simpa using hmom 0
      rw [hform 0, hv, hLzero 1 (by omega), hLzero 0 (by omega)]
      ring
    · have hv : (∑ i : Fin 6, v i * lam i ^ 1) = 0 := by
        simpa using hmom 1
      rw [hform 1, hv, hLzero 2 (by omega), hLzero 1 (by omega)]
      ring
    · have hv : (∑ i : Fin 6, v i * lam i ^ 2) = 0 := by
        simpa using hmom 2
      rw [hform 2, hv, hLzero 3 (by omega), hLzero 2 (by omega)]
      ring
    · have hv : (∑ i : Fin 6, v i * lam i ^ 3) = 0 := by
        simpa using hmom 3
      rw [hform 3, hv, hLzero 4 (by omega), hLzero 3 (by omega)]
      ring
    · rw [hform 4, show (∑ i : Fin 6, v i * lam i ^ 4) = a by rfl,
        hLfive, hLzero 4 (by omega)]
      ring
    · rw [hform 5, hLfive]
      dsimp [b, L₆]
      ring
  have hd : d = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hlam
    exact hdMom
  refine ⟨b, ?_⟩
  intro i
  have hdi := congrFun hd i
  change v i - nw i * (a * lam i + b) = 0 at hdi
  rw [sub_eq_zero] at hdi
  simpa [a, nw] using hdi

end

end ProofProject
