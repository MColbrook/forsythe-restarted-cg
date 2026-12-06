module

public import ProofProject.ThreeStepCoefficientConvergence

@[expose] public section


/-!
# Limiting cubic factors for restart three

The summable coefficient increments give one limiting monic cubic on each
parity.  Their product minus the limiting energy is the fixed degree-six
completion polynomial.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- Evaluation of a limiting monic cubic, with coefficients in increasing
monomial order. -/
def threeStepLimitEval (c : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  generalMonicEval 3 c t

/-- The polynomial represented by `threeStepLimitEval`. -/
def threeStepLimitPolynomial (c : Fin 3 → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 3 + Polynomial.C (c 2) * Polynomial.X ^ 2 +
    Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0)

@[simp]
theorem threeStepLimitPolynomial_eval (c : Fin 3 → ℝ) (t : ℝ) :
    (threeStepLimitPolynomial c).eval t = threeStepLimitEval c t := by
  simp [threeStepLimitPolynomial, threeStepLimitEval, generalMonicEval,
    lowerPolynomialEval, Fin.sum_univ_three]
  ring

theorem threeStepLimitPolynomial_isMonicOfDegree (c : Fin 3 → ℝ) :
    Polynomial.IsMonicOfDegree (threeStepLimitPolynomial c) 3 := by
  rw [show threeStepLimitPolynomial c = Polynomial.X ^ 3 +
      (Polynomial.C (c 2) * Polynomial.X ^ 2 +
        Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0)) by
    simp [threeStepLimitPolynomial, add_assoc]]
  apply (Polynomial.isMonicOfDegree_X_pow ℝ 3).add_right
  calc
    (Polynomial.C (c 2) * Polynomial.X ^ 2 +
          Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0)).natDegree ≤ 2 := by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_X_pow_le 2)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans
            Polynomial.natDegree_X_le |>.trans (by omega)
      · simp
    _ < 3 := by omega

/-- The limiting completion polynomial `P_even P_odd - H`. -/
def threeStepCompletionPolynomial
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) : Polynomial ℝ :=
  threeStepLimitPolynomial cEven * threeStepLimitPolynomial cOdd -
    Polynomial.C H

@[simp]
theorem threeStepCompletionPolynomial_eval
    (cEven cOdd : Fin 3 → ℝ) (H t : ℝ) :
    (threeStepCompletionPolynomial cEven cOdd H).eval t =
      threeStepLimitEval cEven t * threeStepLimitEval cOdd t - H := by
  simp [threeStepCompletionPolynomial]

theorem threeStepCompletionPolynomial_isMonicOfDegree
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) :
    Polynomial.IsMonicOfDegree
      (threeStepCompletionPolynomial cEven cOdd H) 6 := by
  unfold threeStepCompletionPolynomial
  apply ((threeStepLimitPolynomial_isMonicOfDegree cEven).mul
    (threeStepLimitPolynomial_isMonicOfDegree cOdd)).sub
  rw [Polynomial.natDegree_C]
  norm_num

/-- Spectral values satisfying the limiting degree-six completion equation. -/
def threeStepCompletionValues (lam : ι → ℝ)
    (cEven cOdd : Fin 3 → ℝ) (H : ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i ↦
    threeStepLimitEval cEven (lam i) * threeStepLimitEval cOdd (lam i) = H).image lam

/-- Distinct spectral values carried by the nonzero coordinates of a state. -/
def threeStepActiveSpectralValues (lam u : ι → ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i ↦ u i ≠ 0).image lam

theorem threeStepCompletionValues_card_le_six
    (lam : ι → ℝ) (cEven cOdd : Fin 3 → ℝ) (H : ℝ) :
    (threeStepCompletionValues lam cEven cOdd H).card ≤ 6 := by
  let p := threeStepCompletionPolynomial cEven cOdd H
  have hpdeg : p.natDegree = 6 :=
    (threeStepCompletionPolynomial_isMonicOfDegree cEven cOdd H).natDegree_eq
  have hpne : p ≠ 0 :=
    (threeStepCompletionPolynomial_isMonicOfDegree cEven cOdd H).monic.ne_zero
  have hsubset : threeStepCompletionValues lam cEven cOdd H ⊆ p.roots.toFinset := by
    intro t ht
    rw [threeStepCompletionValues, Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
    unfold Polynomial.IsRoot p
    rw [threeStepCompletionPolynomial_eval]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp hi).2
  calc
    (threeStepCompletionValues lam cEven cOdd H).card ≤ p.roots.toFinset.card :=
      Finset.card_le_card hsubset
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = 6 := hpdeg

theorem tendsto_threeStepLimitEval_of_coefficients
    {c : ℕ → Fin 3 → ℝ} {cStar : Fin 3 → ℝ}
    (hc : Tendsto c atTop (nhds cStar)) (t : ℝ) :
    Tendsto (fun n ↦ generalMonicEval 3 (c n) t) atTop
      (nhds (threeStepLimitEval cStar t)) := by
  unfold generalMonicEval threeStepLimitEval lowerPolynomialEval
  apply tendsto_const_nhds.add
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.1 hc j).mul tendsto_const_nhds)

/-- The coefficient and energy limits, together with the limiting two-block
products on both parities. -/
theorem threeStepOrbit_exists_limit_factors
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1))) :
    ∃ cEven cOdd : Fin 3 → ℝ, ∃ H : ℝ,
      0 < H ∧
      Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
        atTop (nhds cEven) ∧
      Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n + 1)))
        atTop (nhds cOdd) ∧
      Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H) ∧
      (∀ t : ℝ, Tendsto
        (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
        atTop
        (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t))) ∧
      (∀ t : ℝ, Tendsto
        (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2)) t)
        atTop
        (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t))) := by
  obtain ⟨cEven, cOdd, hcEven, hcOdd⟩ :=
    threeStepOrbit_coefficients_converge_by_parity hblock
  obtain ⟨H, hH, hHtend⟩ := threeStepOrbit_exists_energy_limit hblock
  refine ⟨cEven, cOdd, H, hH, hcEven, hcOdd, hHtend, ?_, ?_⟩
  · intro t
    have he := tendsto_threeStepLimitEval_of_coefficients hcEven t
    have ho := tendsto_threeStepLimitEval_of_coefficients hcOdd t
    simpa [threeStepBlockProduct, threeStepEval] using he.mul ho
  · intro t
    have ho := tendsto_threeStepLimitEval_of_coefficients hcOdd t
    have he := tendsto_threeStepLimitEval_of_coefficients hcEven t
    have heshift : Tendsto
        (fun n ↦ generalMonicEval 3
          (threeStepCoefficients lam (y (2 * n + 2))) t)
        atTop (nhds (threeStepLimitEval cEven t)) := by
      convert he.comp (tendsto_add_atTop_nat 1) using 1
      ext n
      congr 3
    convert ho.mul heshift using 1
    · ext n
      simp [threeStepBlockProduct, threeStepEval, mul_comm]
    · ring

end

end ProofProject
