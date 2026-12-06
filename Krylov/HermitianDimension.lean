module
public import ProofProject.RestartAtLeastFourFinal

/-! # Counterexamples above the least dimension

The spectral orbit and its Hopf construction are due to Colbrook, Stepaniants and Townsend.
The diagonal realisation follows `ProofProject.SquaredWeightCounterexampleRealization` and
`ProofProject.DiagonalCounterexampleRealization`. Additional eigenvalues equal to one have
zero initial spectral weight.
-/

@[expose] public section
noncomputable section

open ProofProject Filter
open scoped BigOperators

namespace ForsytheKrylov.Hermitian

/-- A diagonal SPD system of the given order with an exact nonterminating
CG trajectory whose even signed normalised residuals have no limit. -/
def HasCGCounterexampleAt (s n : ℕ) : Prop :=
  ∃ (A : RealMatrix n) (b x₀ : RealVector n) (x : ℕ → RealVector n),
    A.IsDiag ∧ A.PosDef ∧ IsRestartedCGTrajectory s A b x₀ x ∧
    NeverTerminates A b x ∧ ¬ ∃ y : RealVector n,
      ConvergesInEuclideanNorm (fun k ↦ normalizedResidual A b (x (2*k))) y

private theorem realizeCG
    {s n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i)
    (w : ℕ → Fin n → ℝ)
    (p : ℕ → Polynomial ℝ)
    (hwnonneg : ∀ k i, 0 ≤ w k i)
    (hwsum : ∀ k, ∑ i : Fin n, w k i = 1)
    (hp0 : ∀ k, (p k).eval 0 = 1)
    (hdeg : ∀ k, (p k).natDegree ≤ s)
    (henergy : ∀ k,
      0 < ∑ i : Fin n, w k i * (p k).eval (lam i) ^ 2)
    (hweightStep : ∀ k i,
      w (k + 1) i =
        w k i * (p k).eval (lam i) ^ 2 /
          ∑ j : Fin n, w k j * (p k).eval (lam j) ^ 2)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin n,
        w k i * (p k).eval (lam i) * lam i ^ (j : ℕ) = 0)
    (hnonconvergent :
      ¬ ∃ wStar : Fin n → ℝ,
        Tendsto (fun k ↦ w (2 * k)) atTop (nhds wStar)) :
    HasCGCounterexampleAt s n := by
  let r := polynomialResidualOrbit lam (w 0) p
  have hrWeight := polynomialResidualOrbit_normalizedSquaredWeight
    lam w p hwnonneg hwsum henergy hweightStep
  have hrstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i := by
    intro k i
    rfl
  have hractive : ∀ k, ∃ i, r k i ≠ 0 := by
    intro k
    by_contra hnone
    push Not at hnone
    have hsumzero : (∑ i : Fin n, r k i ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hnone i, zero_pow (by norm_num : 2 ≠ 0)]
    linarith [((hrWeight k).1)]
  have hrmom : ∀ k (j : Fin s),
      ∑ i : Fin n, r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0 := by
    intro k j
    let D := ∑ i : Fin n, r k i ^ 2
    have hDpos : 0 < D := by simpa [D] using (hrWeight k).1
    have hrSq (i : Fin n) : r k i ^ 2 = D * w k i := by
      have hi := congrFun (hrWeight k).2 i
      change r k i ^ 2 / D = w k i at hi
      have hi' := (div_eq_iff hDpos.ne').mp hi
      simpa only [mul_comm] using hi'
    calc
      (∑ i : Fin n, r (k + 1) i * r k i * lam i ^ (j : ℕ)) =
          D * (∑ i : Fin n,
            w k i * (p k).eval (lam i) * lam i ^ (j : ℕ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [hrstep]
            calc
              (p k).eval (lam i) * r k i * r k i * lam i ^ (j : ℕ) =
                  (p k).eval (lam i) * (r k i ^ 2) * lam i ^ (j : ℕ) := by
                    ring
              _ = D * (w k i * (p k).eval (lam i) * lam i ^ (j : ℕ)) := by
                    rw [hrSq]
                    ring
      _ = 0 := by rw [hmom, mul_zero]
  have hrnonconvergent :
      ¬ ∃ y : RealVector n,
        ConvergesInEuclideanNorm
          (fun k ↦ (euclideanNorm (r (2 * k)))⁻¹ • r (2 * k)) y := by
    rintro ⟨y, hy⟩
    apply hnonconvergent
    refine ⟨spectralWeight y, ?_⟩
    have ht := spectralWeight_tendsto_of_convergesInEuclideanNorm hy
    convert ht using 1
    funext k
    rw [spectralWeight_normalized_eq_normalizedSquaredWeight
      (r (2 * k)) ((hrWeight (2 * k)).1), (hrWeight (2 * k)).2]
  obtain ⟨x, hres, hx, hnever⟩ :=
    exists_neverTerminating_restartedCGTrajectory_diagonal_of_polynomial_sequence
      hlam 0 r p hp0 hdeg hrstep hrmom hractive
  refine ⟨Matrix.diagonal lam, 0, x 0, x, Matrix.isDiag_diagonal lam,
    posDef_diagonal_of_pos hlam, hx, hnever, ?_⟩
  rintro ⟨y, hy⟩
  exact hrnonconvergent ⟨y, by simpa only [normalizedResidual, hres] using hy⟩

/-- The positive polynomial orbit before it is realised on a diagonal matrix of prescribed order. -/
theorem exists_weight_data {s : ℕ} (hs : 4 ≤ s) :
    Nonempty (SquaredWeightPolynomialCounterexampleData s) := by
  have hc : Nonempty (TwoRestartRealizedRegularHopfConfiguration s) := by
    induction s, hs using Nat.le_induction with
    | base => exact nonempty_twoRestartRealizedRegularHopfConfiguration_four
    | succ k hk hi =>
      obtain ⟨c⟩ := hi
      exact ⟨twoRestartRealizedRegularConfiguration_oneStepElevation
        twoRestartRealizedRegularHopfOneStepPersistence_proved k hk c⟩
  obtain ⟨c⟩ := hc
  let sh := twoRestartRealizedRegularConfiguration_shadowRealization
    (twoRestartRealizedRegularSelectedPostHopfExactWeightShadow
      (fun _ _ conf ↦ conf.hasUniformLocalCompatibility_unconditional)) s hs c
  exact ⟨sh.toPositiveShadow.toReturnOrbit.toOrbit.toCounterexampleData⟩

/-- Real positive diagonal counterexamples for restarted CG, with
the ambient order and the restart length independently quantified. -/
theorem cg_counterexample_of_dimension {s n : ℕ} (hs : 4 ≤ s) (hn : s+4 ≤ n) :
    HasCGCounterexampleAt s n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨data⟩ := exists_weight_data hs
  let L := Fin.append data.lam (fun _ : Fin m ↦ (1 : ℝ))
  let W := fun k ↦ Fin.append (data.weight k) (fun _ : Fin m ↦ (0 : ℝ))
  have henergy k : (∑ i, W k i * (data.polynomial k).eval (L i)^2) =
      ∑ i, data.weight k i * (data.polynomial k).eval (data.lam i)^2 := by
    rw [Fin.sum_univ_add]
    simp [W, L]
  apply realizeCG L _ W data.polynomial _ _ data.polynomial_zero data.polynomial_degree
  · intro k
    rw [henergy]
    exact data.energy_pos k
  · intro k i
    rw [henergy]
    induction i using Fin.addCases with
    | left i => simpa [W, L] using data.weight_step k i
    | right i => simp [W]
  · intro k j
    rw [Fin.sum_univ_add]
    simpa [W, L] using data.galerkin k j
  · rintro ⟨y, hy⟩
    apply data.even_weight_nonconvergent
    refine ⟨fun i ↦ y (Fin.castAdd m i), tendsto_pi_nhds.mpr (fun i ↦ ?_)⟩
    simpa [W] using (tendsto_pi_nhds.mp hy (Fin.castAdd m i))
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [L] using data.spectrum_pos i
    | right i => simp [L]
  · intro k i
    induction i using Fin.addCases with
    | left i => simpa [W] using data.weight_nonneg k i
    | right i => simp [W]
  · intro k
    rw [Fin.sum_univ_add]
    simpa [W] using data.weight_sum k

end ForsytheKrylov.Hermitian
