module

public import ProofProject.FourNodeNeutralCocycle
public import ProofProject.CocycleContradiction

@[expose] public section


/-!
# Exact increment of the restart-two neutral cocycle

This module connects the two-block weight recurrence to the reduced logarithmic
remainder. The analytic estimate for that remainder is in
`FourNodeNeutralCocycle`.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def evenNeutralCocycle (S : Finset ι) (y : ℕ → ι → ℝ)
    (external : ι) (Lambda : ι → ℝ) (n : ℕ) : ℝ :=
  Real.log (spectralWeight (y (2 * n)) external) +
    ∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n)) j)

def evenNeutralRemainder (lam : ι → ℝ) (S : Finset ι)
    (y : ℕ → ι → ℝ) (external : ι) (Lambda : ι → ℝ)
    (aE bE aO bO h : ℝ) (n : ℕ) : ℝ :=
  let eps := evenQuarticResidualPolynomial lam y aE bE aO bO h n
  let Ho := twoStepOrbitEnergy lam y (2 * n + 1)
  Real.log (1 - eps.eval (lam external) / (2 * h - Ho)) +
    ∑ j ∈ S, Lambda j * Real.log (1 + eps.eval (lam j) / Ho)

/-- The exact identity, after the limiting quartic has value `h` on the
four core nodes and `-h` at the neutral external node. -/
theorem evenNeutralCocycle_increment
    {lam : ι → ℝ} {S : Finset ι} {y : ℕ → ι → ℝ}
    {external : ι} {Lambda : ι → ℝ}
    {aE bE aO bO h : ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    (hLambda : ∑ j ∈ S, Lambda j = 1)
    (hcore : ∀ j ∈ S,
      twoStepLimitEval aE bE (lam j) * twoStepLimitEval aO bO (lam j) = h)
    (hexternal :
      twoStepLimitEval aE bE (lam external) *
        twoStepLimitEval aO bO (lam external) = -h)
    (n : ℕ)
    (hweightExternal : 0 < spectralWeight (y (2 * n)) external)
    (hweightCore : ∀ j ∈ S, 0 < spectralWeight (y (2 * n)) j)
    (hA : 0 < 2 * h - twoStepOrbitEnergy lam y (2 * n + 1))
    (hsmallExternal :
      |(evenQuarticResidualPolynomial lam y aE bE aO bO h n).eval
          (lam external)| < 2 * h - twoStepOrbitEnergy lam y (2 * n + 1))
    (hsmallCore : ∀ j ∈ S,
      |(evenQuarticResidualPolynomial lam y aE bE aO bO h n).eval (lam j)| <
        twoStepOrbitEnergy lam y (2 * n + 1)) :
    evenNeutralCocycle S y external Lambda (n + 1) -
        evenNeutralCocycle S y external Lambda n =
      2 * Real.log
          ((2 * h - twoStepOrbitEnergy lam y (2 * n + 1)) /
            twoStepOrbitEnergy lam y (2 * n)) +
        2 * evenNeutralRemainder lam S y external Lambda aE bE aO bO h n := by
  let eps := evenQuarticResidualPolynomial lam y aE bE aO bO h n
  let He := twoStepOrbitEnergy lam y (2 * n)
  let Ho := twoStepOrbitEnergy lam y (2 * n + 1)
  let A := 2 * h - Ho
  let q : ι → ℝ := fun i ↦
    twoBlockProduct lam (spectralWeight (y (2 * n)))
      (spectralWeight (y (2 * n + 1))) (lam i)
  have hHe : 0 < He := twoStepOrbit_energy_pos hblock (2 * n)
  have hHo : 0 < Ho := twoStepOrbit_energy_pos hblock (2 * n + 1)
  have hA' : 0 < A := by simpa [A, Ho] using hA
  have hqExternal : q external = -(A - eps.eval (lam external)) := by
    have he := evenQuarticResidualPolynomial_eval
      lam y aE bE aO bO h (lam external) n
    dsimp [eps, q, A, Ho]
    rw [hexternal] at he
    linarith
  have hqCore (j : ι) (hj : j ∈ S) : q j = Ho + eps.eval (lam j) := by
    have he := evenQuarticResidualPolynomial_eval
      lam y aE bE aO bO h (lam j) n
    dsimp [eps, q, Ho]
    rw [hcore j hj] at he
    linarith
  have hExtFactor : 0 < A - eps.eval (lam external) := by
    have habs : eps.eval (lam external) < A :=
      (le_abs_self _).trans_lt (by simpa [eps, A, Ho] using hsmallExternal)
    linarith
  have hCoreFactor (j : ι) (hj : j ∈ S) : 0 < Ho + eps.eval (lam j) := by
    have habs : -eps.eval (lam j) < Ho :=
      (neg_le_abs _).trans_lt (by simpa [eps, Ho] using hsmallCore j hj)
    linarith
  have hqExternalNe : q external ≠ 0 := by
    rw [hqExternal]
    exact neg_ne_zero.mpr hExtFactor.ne'
  have hqCoreNe (j : ι) (hj : j ∈ S) : q j ≠ 0 := by
    rw [hqCore j hj]
    exact (hCoreFactor j hj).ne'
  have hExtInc := log_spectralWeight_twoBlock_increment
    hblock (2 * n) external hweightExternal hqExternalNe
  have hCoreInc (j : ι) (hj : j ∈ S) :=
    log_spectralWeight_twoBlock_increment
      hblock (2 * n) j (hweightCore j hj) (hqCoreNe j hj)
  have hqExternalAbs : |q external| = A - eps.eval (lam external) := by
    rw [hqExternal, abs_neg, abs_of_pos hExtFactor]
  have hqCoreAbs (j : ι) (hj : j ∈ S) :
      |q j| = Ho + eps.eval (lam j) := by
    rw [hqCore j hj, abs_of_pos (hCoreFactor j hj)]
  have hraw :
      evenNeutralCocycle S y external Lambda (n + 1) -
          evenNeutralCocycle S y external Lambda n =
        (2 * Real.log (A - eps.eval (lam external)) - Real.log He - Real.log Ho) +
          ∑ j ∈ S, Lambda j *
            (2 * Real.log (Ho + eps.eval (lam j)) - Real.log He - Real.log Ho) := by
    rw [show evenNeutralCocycle S y external Lambda (n + 1) =
        Real.log (spectralWeight (y (2 * n + 2)) external) +
          ∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n + 2)) j) by
      simp [evenNeutralCocycle, Nat.mul_add]]
    unfold evenNeutralCocycle
    rw [show
        Real.log (spectralWeight (y (2 * n + 2)) external) +
            (∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n + 2)) j)) -
          (Real.log (spectralWeight (y (2 * n)) external) +
            ∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n)) j)) =
          (Real.log (spectralWeight (y (2 * n + 2)) external) -
            Real.log (spectralWeight (y (2 * n)) external)) +
          ((∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n + 2)) j)) -
            ∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n)) j)) by ring]
    rw [show
        (∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n + 2)) j)) -
            ∑ j ∈ S, Lambda j * Real.log (spectralWeight (y (2 * n)) j) =
          ∑ j ∈ S, Lambda j *
            (Real.log (spectralWeight (y (2 * n + 2)) j) -
              Real.log (spectralWeight (y (2 * n)) j)) by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring]
    rw [hExtInc]
    simp only [twoStepOrbitEnergy] at hExtInc hCoreInc ⊢
    change |q external| = _ at hqExternalAbs
    rw [hqExternalAbs]
    apply congrArg (fun x : ℝ ↦
      (2 * Real.log (A - eps.eval (lam external)) - Real.log He - Real.log Ho) + x)
    apply Finset.sum_congr rfl
    intro j hj
    rw [hCoreInc j hj]
    have habs := hqCoreAbs j hj
    change
      |twoBlockProduct lam (spectralWeight (y (2 * n)))
        (spectralWeight (y (2 * n + 1))) (lam j)| =
          Ho + eps.eval (lam j) at habs
    rw [habs]
    simp only [He, Ho, twoStepOrbitEnergy, Nat.mul_comm, Nat.add_comm]
  rw [hraw]
  have hExtSplit :
      Real.log (A - eps.eval (lam external)) =
        Real.log A + Real.log (1 - eps.eval (lam external) / A) := by
    have hfrac : 0 < 1 - eps.eval (lam external) / A := by
      rw [sub_pos, div_lt_one hA']
      exact (le_abs_self _).trans_lt
        (by simpa [eps, A, Ho] using hsmallExternal)
    rw [show A - eps.eval (lam external) =
        A * (1 - eps.eval (lam external) / A) by
      field_simp [hA'.ne']]
    exact Real.log_mul hA'.ne' hfrac.ne'
  have hCoreSplit (j : ι) (hj : j ∈ S) :
      Real.log (Ho + eps.eval (lam j)) =
        Real.log Ho + Real.log (1 + eps.eval (lam j) / Ho) := by
    have hfrac : 0 < 1 + eps.eval (lam j) / Ho := by
      rw [show 1 + eps.eval (lam j) / Ho =
          (Ho + eps.eval (lam j)) / Ho by field_simp [hHo.ne']]
      exact div_pos (hCoreFactor j hj) hHo
    rw [show Ho + eps.eval (lam j) =
        Ho * (1 + eps.eval (lam j) / Ho) by
      field_simp [hHo.ne']]
    exact Real.log_mul hHo.ne' hfrac.ne'
  rw [hExtSplit]
  have hsumRewrite :
      (∑ j ∈ S, Lambda j *
        (2 * Real.log (Ho + eps.eval (lam j)) - Real.log He - Real.log Ho)) =
      ∑ j ∈ S, Lambda j *
        (2 * (Real.log Ho + Real.log (1 + eps.eval (lam j) / Ho)) -
          Real.log He - Real.log Ho) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hCoreSplit j hj]
  rw [hsumRewrite]
  have hsumExpand :
      (∑ j ∈ S, Lambda j *
        (2 * (Real.log Ho + Real.log (1 + eps.eval (lam j) / Ho)) -
          Real.log He - Real.log Ho)) =
        (Real.log Ho - Real.log He) * (∑ j ∈ S, Lambda j) +
          2 * ∑ j ∈ S, Lambda j * Real.log (1 + eps.eval (lam j) / Ho) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsumExpand, hLambda]
  have hlogDiv : Real.log (A / He) = Real.log A - Real.log He :=
    Real.log_div hA'.ne' hHe.ne'
  dsimp [evenNeutralRemainder]
  dsimp [eps, Ho] at *
  rw [hlogDiv]
  ring

end

end ProofProject
