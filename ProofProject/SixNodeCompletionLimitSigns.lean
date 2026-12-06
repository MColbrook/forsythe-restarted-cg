module

public import ProofProject.SixNodeNonnegativeFixedCycleSigns
public import ProofProject.ThreeStepCompletionExactReturnLimits
public import ProofProject.FiveNodeCompletionOmegaBridge

@[expose] public section


/-!
# Fixed-sheet signs from a six-node completion limit

The normalized completion retraction need not stay uniformly away from the
boundary of the simplex.  Instead, take one simplex cluster point, pass the
ambient block orthogonality and energy to that point, and recover a quadratic
there.  The boundary-safe fixed-sheet sign theorem then determines the signs
of the common limiting even cubic.  Coefficient convergence transfers those
strict signs back to both the current retraction and its exact two-block
return.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a six-node completion, the limiting even cubic lies on the positively
oriented fixed sheet, even when the simplex cluster point used to recover it
has zero coordinates. -/
theorem ThreeStepCompletionData.ordered_sixNode_limit_fixedSheetSigns
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    SixNodeFixedSheetCubicSigns
      (orderedCompletionSpectrum hlam data hcard)
      (threeStepLimitPolynomial data.cEven) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let r : ℕ → Fin 6 → ℝ := orderedCompletionRetraction hlam data hcard
  have hrSimplex (n : ℕ) : r n ∈ stdSimplex ℝ (Fin 6) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) n
  obtain ⟨w, hwSimplex, phi, hphi, hwSub⟩ :=
    (isCompact_stdSimplex ℝ (Fin 6)).tendsto_subseq hrSimplex
  have hwCluster : MapClusterPt w atTop r := by
    exact MapClusterPt.of_comp hphi.tendsto_atTop hwSub.mapClusterPt
  obtain ⟨psi, hpsi, hwFull⟩ :=
    orderedCompletionRetraction_mapClusterPt_fullWeight
      hlam hblock data hcard hwCluster
  let wFull : ι → ℝ := orderedCompletionExtension hlam data hcard w
  have hc : Tendsto
      (fun n ↦ threeStepCoefficients lam (y (2 * psi n))) atTop
      (nhds data.cEven) := by
    simpa [Function.comp_def] using
      data.even_coefficients.comp hpsi.tendsto_atTop
  have horthFull : ∀ j : Fin 3,
      ∑ i : ι, wFull i * threeStepLimitEval data.cEven (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    let s : ℕ → ℝ := fun n ↦
      ∑ i : ι, spectralWeight (y (2 * psi n)) i *
        generalMonicEval 3
          (threeStepCoefficients lam (y (2 * psi n))) (lam i) *
        lam i ^ (j : ℕ)
    have hs : Tendsto s atTop
        (nhds (∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) *
          lam i ^ (j : ℕ))) := by
      dsimp [s]
      apply tendsto_finsetSum
      intro i _
      exact ((tendsto_pi_nhds.1 hwFull i).mul
        (tendsto_threeStepLimitEval_of_coefficients hc (lam i))).mul
          tendsto_const_nhds
    have hsZero : Tendsto s atTop (nhds 0) := by
      have heq : s = fun _ ↦ 0 := by
        funext n
        exact isThreeStepSpectralBlock_orthogonal
          (hblock (2 * psi n)) j
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hs hsZero
  have henergyFull :
      ∑ i : ι, wFull i *
        threeStepLimitEval data.cEven (lam i) ^ 2 = data.energy := by
    let s : ℕ → ℝ := fun n ↦
      ∑ i : ι, spectralWeight (y (2 * psi n)) i *
        generalMonicEval 3
          (threeStepCoefficients lam (y (2 * psi n))) (lam i) ^ 2
    have hs : Tendsto s atTop
        (nhds (∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) ^ 2)) := by
      dsimp [s]
      apply tendsto_finsetSum
      intro i _
      exact (tendsto_pi_nhds.1 hwFull i).mul
        ((tendsto_threeStepLimitEval_of_coefficients hc (lam i)).pow 2)
    have hsEnergy : Tendsto s atTop (nhds data.energy) := by
      have hdata := data.energy_tendsto.comp
        (hpsi.const_mul (by omega : 0 < 2)).tendsto_atTop
      have heq : s = fun n ↦ threeStepOrbitEnergy lam y (2 * psi n) := by
        funext n
        rfl
      rw [heq]
      change Tendsto (fun n ↦ threeStepOrbitEnergy lam y (2 * psi n))
        atTop (nhds data.energy) at hdata
      exact hdata
    exact tendsto_nhds_unique hs hsEnergy
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam data hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 data.cEven (mu i) *
        mu i ^ (j : ℕ) = 0 := by
    intro j
    have hsum := sum_orderedCompletionExtension_mul
      hlam data hcard w
      (fun i ↦ threeStepLimitEval data.cEven (lam i) *
        lam i ^ (j : ℕ))
    calc
      ∑ i : Fin 6, w i * generalMonicEval 3 data.cEven (mu i) *
          mu i ^ (j : ℕ) =
          ∑ i : Fin 6, w i *
            (threeStepLimitEval data.cEven (mu i) * mu i ^ (j : ℕ)) := by
              simp only [threeStepLimitEval, mul_assoc]
      _ = ∑ i : ι, wFull i *
          threeStepLimitEval data.cEven (lam i) * lam i ^ (j : ℕ) := by
            simpa only [mu, orderedCompletionSpectrum, wFull, mul_assoc]
              using hsum
      _ = 0 := horthFull j
  have henergy :
      generalMonicEnergy 3 mu w data.cEven = data.energy := by
    unfold generalMonicEnergy
    have hsum := sum_orderedCompletionExtension_mul
      hlam data hcard w
      (fun i ↦ threeStepLimitEval data.cEven (lam i) ^ 2)
    have hh := henergyFull
    rw [← hsum] at hh
    simpa only [mu, orderedCompletionSpectrum, threeStepLimitEval, wFull]
      using hh
  have henergyPos : 0 < generalMonicEnergy 3 mu w data.cEven := by
    rw [henergy]
    exact data.energy_pos
  obtain ⟨k, hrecover⟩ :=
    sixNode_cubic_recovery_exists hord.injective horth henergyPos.ne'
  let phase : SixNodeFactorPhase mu := {
    weight := w
    cubic := threeStepLimitPolynomial data.cEven
    secondKind := sixNodeRecoveredQuadratic k
    energy := generalMonicEnergy 3 mu w data.cEven
    cubic_monic := threeStepLimitPolynomial_isMonicOfDegree data.cEven
    secondKind_monic := sixNodeRecoveredQuadratic_isMonicOfDegree k
    energy_ne := henergyPos.ne'
    recovery := by
      intro i
      simpa [threeStepLimitEval] using hrecover i }
  have hfixed :
      threeStepLimitPolynomial data.cEven *
          threeStepLimitPolynomial data.cOdd =
        sixNodeNodalPolynomial mu + Polynomial.C data.energy := by
    apply sixNode_fixedSheet_of_product_at_nodes hord.injective
      (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
      (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)
    intro i
    simpa [mu] using data.ordered_completion_equation hlam hcard i
  have hsigns := phase.cubicSigns_of_nonnegative_fixedSheet
    hord hwSimplex.1 henergyPos data.energy_pos hfixed
  simpa [phase, mu] using hsigns

/-- The strict limiting orientation transfers simultaneously to the current
completion retraction and to its exact two-block return. -/
theorem ThreeStepCompletionData.eventually_ordered_sixNode_current_return_fixedSheetSigns
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns
          (orderedCompletionSpectrum hlam data hcard)
          (sixNodeCanonicalCubic
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) ∧
        SixNodeFixedSheetCubicSigns
          (orderedCompletionSpectrum hlam data hcard)
          (sixNodeCanonicalCubic
            (orderedCompletionSpectrum hlam data hcard)
            (threeStepWeightReturn
              (orderedCompletionSpectrum hlam data hcard)
              (orderedCompletionRetraction hlam data hcard n))) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let r : ℕ → Fin 6 → ℝ := orderedCompletionRetraction hlam data hcard
  let R : ℕ → Fin 6 → ℝ := fun n ↦ threeStepWeightReturn mu (r n)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    data.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  have h0' : threeStepLimitEval data.cEven (mu 0) < 0 := by
    simpa [mu] using h0
  have h1' : 0 < threeStepLimitEval data.cEven (mu 1) := by
    simpa [mu] using h1
  have h2' : 0 < threeStepLimitEval data.cEven (mu 2) := by
    simpa [mu] using h2
  have h3' : threeStepLimitEval data.cEven (mu 3) < 0 := by
    simpa [mu] using h3
  have h4' : threeStepLimitEval data.cEven (mu 4) < 0 := by
    simpa [mu] using h4
  have h5' : 0 < threeStepLimitEval data.cEven (mu 5) := by
    simpa [mu] using h5
  have hcCurrent : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu (r n)) atTop
      (nhds data.cEven) := by
    simpa only [mu, r] using
      data.ordered_retraction_coefficients_tendsto_even
        hlam hblock hcard
  have hcReturn : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu (R n)) atTop
      (nhds data.cEven) := by
    simpa only [mu, r, R] using
      data.ordered_retraction_return_coefficients_tendsto_even
        hlam hblock hcard
  have current_neg (i : Fin 6)
      (hi : threeStepLimitEval data.cEven (mu i) < 0) :
      ∀ᶠ n in atTop, threeStepWeightEval mu (r n) (mu i) < 0 := by
    have ht := tendsto_threeStepLimitEval_of_coefficients hcCurrent (mu i)
    simpa [threeStepWeightEval] using
      ht.eventually (eventually_lt_nhds hi)
  have current_pos (i : Fin 6)
      (hi : 0 < threeStepLimitEval data.cEven (mu i)) :
      ∀ᶠ n in atTop, 0 < threeStepWeightEval mu (r n) (mu i) := by
    have ht := tendsto_threeStepLimitEval_of_coefficients hcCurrent (mu i)
    simpa [threeStepWeightEval] using
      ht.eventually (eventually_gt_nhds hi)
  have return_neg (i : Fin 6)
      (hi : threeStepLimitEval data.cEven (mu i) < 0) :
      ∀ᶠ n in atTop, threeStepWeightEval mu (R n) (mu i) < 0 := by
    have ht := tendsto_threeStepLimitEval_of_coefficients hcReturn (mu i)
    simpa [threeStepWeightEval] using
      ht.eventually (eventually_lt_nhds hi)
  have return_pos (i : Fin 6)
      (hi : 0 < threeStepLimitEval data.cEven (mu i)) :
      ∀ᶠ n in atTop, 0 < threeStepWeightEval mu (R n) (mu i) := by
    have ht := tendsto_threeStepLimitEval_of_coefficients hcReturn (mu i)
    simpa [threeStepWeightEval] using
      ht.eventually (eventually_gt_nhds hi)
  have hcurrent : ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns mu (sixNodeCanonicalCubic mu (r n)) := by
    filter_upwards [current_neg 0 h0', current_pos 1 h1',
      current_pos 2 h2', current_neg 3 h3', current_neg 4 h4',
      current_pos 5 h5'] with n hn0 hn1 hn2 hn3 hn4 hn5
    simpa [SixNodeFixedSheetCubicSigns] using
      And.intro hn0 (And.intro hn1 (And.intro hn2
        (And.intro hn3 (And.intro hn4 hn5))))
  have hreturn : ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns mu (sixNodeCanonicalCubic mu (R n)) := by
    filter_upwards [return_neg 0 h0', return_pos 1 h1',
      return_pos 2 h2', return_neg 3 h3', return_neg 4 h4',
      return_pos 5 h5'] with n hn0 hn1 hn2 hn3 hn4 hn5
    simpa [SixNodeFixedSheetCubicSigns] using
      And.intro hn0 (And.intro hn1 (And.intro hn2
        (And.intro hn3 (And.intro hn4 hn5))))
  filter_upwards [hcurrent, hreturn] with n hn hnR
  simpa only [mu, r, R] using And.intro hn hnR

end

end ProofProject
