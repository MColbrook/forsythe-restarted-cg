module

public import ProofProject.SixNodeTwoFaceCubicGcdColonCancellation
public import ProofProject.SixNodeOneFaceQuadraticGcdRankOneConormal

@[expose] public section


/-!
# Actual self-dual two-face cubic-gcd colon cancellation

The nonnegative two-face weight places the two recovered-quadratic roots in
the closed nodal gaps.  The self-dual fixed-sheet identity prevents the
common cubic from vanishing there.  The concrete four-line probe determinant
is therefore nonzero, so the generic analytic regular-sequence result applies
to both raw current-normal orders.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 9000000

namespace SixNodeCubicGcdSplitRootData

/-- Under the standard nonnegative self-dual two-face hypotheses, an
analytic coefficient matrix exists and its actual probe determinant is
nonzero. -/
theorem nonempty_analyticTwoFaceFourLineCurrentNormalCoefficientData_determinant_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    ∃ coeff : AnalyticTwoFaceFourLineCurrentNormalCoefficientData d
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hfixed,
      coeff.data.determinant 0 ≠ 0 := by
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [hbaseGamma]
    · by_cases hib : i = beta
      · subst i
        rw [hbaseBeta]
      · exact (hbaseRetained i hig hib).le
  have henergyNonnegative : 0 ≤ threeStepWeightEnergy lam base := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hbaseNonnegative i) (sq_nonneg _)
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    lt_of_le_of_ne henergyNonnegative henergy.symm
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective hdet henergy
  have hphaseNonnegative : ∀ i, 0 ≤ phase.weight i := by
    simpa only [hphase.weight_eq] using hbaseNonnegative
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) := by
    have hs := phase.cubicSigns_of_nonnegative_fixedSheet
      (Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
      hord hphaseNonnegative
      (by simpa only [hphase.energy_eq] using henergyPos)
      henergyPos
      (by simpa only [hphase.cubic_eq] using hfixed)
    simpa only [hphase.cubic_eq] using hs
  obtain ⟨rho, hrho, sigma, hsigma, hphaseK⟩ :=
    phase.exists_secondKind_rootRectangle_of_nonnegative
      hord hphaseNonnegative
        (by simpa only [hphase.energy_eq] using henergyPos)
        (by simpa only [hphase.cubic_eq] using hPsign)
  have hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma) := by
    calc
      sixNodeExplicitRecoveredQuadratic lam base = phase.secondKind :=
        sixNodeExplicitRecoveredQuadratic_eq_secondKind hord.injective hphase
      _ = (X - C rho) * (X - C sigma) := hphaseK
  have hrs : rho < sigma :=
    lt_of_le_of_lt hrho.2
      (lt_of_lt_of_le hord.2.2.1 hsigma.1)
  have hfixedSelf : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam base =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    calc
      sixNodeCanonicalCubic lam base * sixNodeCanonicalCubic lam base =
          sixNodeCanonicalCubic lam base *
            sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
        rw [hself]
      _ = sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base) := hfixed
  have hGne_of_nodal_nonnegative {x : ℝ}
      (hx : 0 ≤ (sixNodeNodalPolynomial lam).eval x) :
      (sixNodeCanonicalCubic lam base).eval x ≠ 0 := by
    intro hzero
    have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hfixedSelf
    simp only [eval_mul, eval_add, eval_C] at heval
    rw [hzero, zero_mul] at heval
    linarith
  have hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0 :=
    hGne_of_nodal_nonnegative
      (sixNodeNodalPolynomial_nonneg_on_one_two hord hrho)
  have hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0 :=
    hGne_of_nodal_nonnegative
      (sixNodeNodalPolynomial_nonneg_on_three_four hord hsigma)
  have hGfactor : sixNodeCanonicalCubic lam base =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    rw [← hPzero]
    exact d.positiveCubic_zero
  have hG₀ : (sixNodeCanonicalCubic lam base).eval r₀ = 0 := by
    simp [hGfactor]
  have hG₁ : (sixNodeCanonicalCubic lam base).eval r₁ = 0 := by
    simp [hGfactor]
  have hG₂ : (sixNodeCanonicalCubic lam base).eval r₂ = 0 := by
    simp [hGfactor]
  have hKne {r : ℝ}
      (hGr : (sixNodeCanonicalCubic lam base).eval r = 0) :
      (sixNodeExplicitRecoveredQuadratic lam base).eval r ≠ 0 := by
    intro hKr
    rw [hK] at hKr
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hKr
    rcases mul_eq_zero.mp hKr with hr | hr
    · have hre : r = rho := sub_eq_zero.mp hr
      rw [hre] at hGr
      exact hGrho hGr
    · have hre : r = sigma := sub_eq_zero.mp hr
      rw [hre] at hGr
      exact hGsigma hGr
  have hK₀ := hKne hG₀
  have hK₁ := hKne hG₁
  have hK₂ := hKne hG₂
  obtain ⟨coeff⟩ := d.exists_analyticTwoFaceFourLineCurrentNormalCoefficientData
    hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hself
  refine ⟨coeff, ?_⟩
  exact coeff.data.determinant_ne_zero_actual hdetNext henergyNext hself
    hPzero hK hrs hK₀ hK₁ hK₂ hGrho hGsigma hr₀r₁ hr₀r₂ hr₁r₂

/-- Fully concrete lower and upper raw colon cancellation on the
self-dual two-face cubic-gcd stratum. -/
theorem analyticPairColonCancellationAt_rawCurrentNormals_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base) :
    AnalyticPairColonCancellationAt
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairColonCancellationAt
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0 := by
  obtain ⟨coeff, hcoeff⟩ :=
    d.nonempty_analyticTwoFaceFourLineCurrentNormalCoefficientData_determinant_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  exact d.analyticPairColonCancellationAt_rawCurrentNormals_of_coefficientData
    hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
      hsum hdet henergy hfixed coeff hcoeff

end SixNodeCubicGcdSplitRootData

end

end ProofProject
