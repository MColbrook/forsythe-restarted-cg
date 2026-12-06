module

public import ProofProject.OneStepDegreeElevationRootAllocation

@[expose] public section


/-!
# The `Delta_R` / `H_R` root partition

Once the old equality roots are enumerated with the `Delta` roots first and
the `H` roots second, the continued factors are formed by adjoining the new
right root to `Delta_R` and the new left root to `H_R`. The theorem below
checks the exact polynomial identity; no asymptotic assertion is used.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

theorem finprod_snoc_snoc_eq_split
    {M : Type*} [CommMonoid M] {a b n : ℕ} (hab : a + b = n)
    (f : Fin n → M) (left right : M) :
    (∏ i : Fin (n + 2), (Fin.snoc (Fin.snoc f left) right) i) =
      ((∏ i : Fin a, f (Fin.cast hab (Fin.castAdd b i))) * right) *
        ((∏ i : Fin b, f (Fin.cast hab (Fin.natAdd a i))) * left) := by
  subst n
  simp only [Fin.prod_snoc, Fin.prod_univ_add]
  ac_rfl

def oneStepElevatedDeltaFactor
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) : ℝ[X] :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  (∏ i : Fin (r + 2),
      (X - C (oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon
          (Fin.cast split (Fin.castAdd (r - 2) i))))) *
    (X - C (oneStepRightNewRoot hr hP hQ C0 1 epsilon))

def oneStepElevatedHFactor
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) : ℝ[X] :=
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  (∏ i : Fin (r - 2),
      (X - C (oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon
          (Fin.cast split (Fin.natAdd (r + 2) i))))) *
    (X - C (oneStepLeftNewRoot hr hP hQ C0 1 epsilon))

theorem oneStepElevatedDeltaFactor_isMonicOfDegree
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) :
    IsMonicOfDegree
      (oneStepElevatedDeltaFactor hr hP hQ C0 root hsimple epsilon)
      (r + 3) := by
  unfold oneStepElevatedDeltaFactor
  simpa [Nat.add_assoc] using
    (isMonicOfDegree_finprod_X_sub_C (r + 2)
      (fun i => oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon
          (Fin.cast (by omega) (Fin.castAdd (r - 2) i)))).mul
      (isMonicOfDegree_X_sub_one
        (oneStepRightNewRoot hr hP hQ C0 1 epsilon))

theorem oneStepElevatedHFactor_isMonicOfDegree
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 : ℝ) (root : Fin (2 * r) → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (epsilon : ℝ) :
    IsMonicOfDegree
      (oneStepElevatedHFactor hr hP hQ C0 root hsimple epsilon)
      (r - 1) := by
  unfold oneStepElevatedHFactor
  have hmonic :=
    (isMonicOfDegree_finprod_X_sub_C (r - 2)
      (fun i => oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon
          (Fin.cast (by omega) (Fin.natAdd (r + 2) i)))).mul
      (isMonicOfDegree_X_sub_one
        (oneStepLeftNewRoot hr hP hQ C0 1 epsilon))
  convert hmonic using 1 <;> omega

/-- Exact elevated-root factorization with the source allocation: the continued old `Delta`
roots plus the new right root form `Delta_R`; the continued old `H` roots
plus the new left root form `H_R`. -/
theorem oneStepElevated_factorIdentity_eventually
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    {C0 : ℝ} (hC0 : 0 < C0) {root : Fin (2 * r) → ℝ}
    (hroot : ∀ i, P.eval (root i) * Q.eval (root i) = C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      oneStepElevatedP epsilon⁻¹ P * oneStepElevatedQ epsilon⁻¹ Q -
          C (oneStepElevatedC epsilon⁻¹ C0) =
        oneStepElevatedDeltaFactor hr hP hQ C0 root hsimple epsilon *
          oneStepElevatedHFactor hr hP hQ C0 root hsimple epsilon := by
  filter_upwards [
      oneStepElevatedMinusPolynomial_eventually_full_root_factorization
        hr hP hQ hC0 hroot hsimple hrootInjective] with epsilon hfactor
  rw [hfactor]
  unfold oneStepAllMinusSheetRoots oneStepElevatedDeltaFactor
    oneStepElevatedHFactor
  let split : (r + 2) + (r - 2) = 2 * r := by omega
  have hpartition := finprod_snoc_snoc_eq_split
    (M := ℝ[X]) split
    (fun i : Fin (2 * r) =>
      X - C (oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon i))
    (X - C (oneStepLeftNewRoot hr hP hQ C0 1 epsilon))
    (X - C (oneStepRightNewRoot hr hP hQ C0 1 epsilon))
  have hcomp :
      (fun i : Fin (2 * r + 2) =>
        X - C (Fin.snoc
          (Fin.snoc
            (oneStepNormalizedElevationOldRootFamily
              P Q C0 1 root hsimple epsilon)
            (oneStepLeftNewRoot hr hP hQ C0 1 epsilon))
          (oneStepRightNewRoot hr hP hQ C0 1 epsilon) i)) =
      Fin.snoc
        (Fin.snoc
          (fun i : Fin (2 * r) =>
            X - C (oneStepNormalizedElevationOldRootFamily
              P Q C0 1 root hsimple epsilon i))
          (X - C (oneStepLeftNewRoot hr hP hQ C0 1 epsilon)))
        (X - C (oneStepRightNewRoot hr hP hQ C0 1 epsilon)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
  rw [hcomp]
  simpa [split] using hpartition

end

end ProofProject
