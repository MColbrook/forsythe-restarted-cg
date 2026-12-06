module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClearedFirstJet

@[expose] public section


/-!
# Reflection of the coefficient germs

The lower and upper raw colon orders are the same signed-weight chart with
the last two scalar coordinates interchanged. Coefficients of the affine
normal and recovered quadratic depend only on the underlying weight, so
their ideal-membership statements transport through that analytic
involution. This lets one coefficient-level calculation supply both
endpoint orderings; the two moving-root evaluations remain distinct and are
handled by the existing lower/upper adapters.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Analytic square-ideal membership is preserved by analytic
precomposition. -/
theorem AnalyticPairSquareMembershipAt.comp_analyticAt
    {f z s : E → ℝ} {x : E}
    (hmem : AnalyticPairSquareMembershipAt f z s x)
    {tau : F → E} {y : F}
    (htau : AnalyticAt ℝ tau y) (htauy : tau y = x) :
    AnalyticPairSquareMembershipAt
      (f ∘ tau) (z ∘ tau) (s ∘ tau) y := by
  obtain ⟨quad, cross, b, hquad, hcross, hb, hdecomp⟩ :=
    hmem.toAnalyticData
  rcases hmem with ⟨hf, hz, hs, _⟩
  have hfAt : AnalyticAt ℝ f (tau y) := by simpa [htauy] using hf
  have hzAt : AnalyticAt ℝ z (tau y) := by simpa [htauy] using hz
  have hsAt : AnalyticAt ℝ s (tau y) := by simpa [htauy] using hs
  have hquadAt : AnalyticAt ℝ quad (tau y) := by
    simpa [htauy] using hquad
  have hcrossAt : AnalyticAt ℝ cross (tau y) := by
    simpa [htauy] using hcross
  have hbAt : AnalyticAt ℝ b (tau y) := by simpa [htauy] using hb
  refine ⟨hfAt.comp htau, hzAt.comp htau, hsAt.comp htau, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun y (quad ∘ tau) (hquadAt.comp htau),
    analyticGermOfFun y (cross ∘ tau) (hcrossAt.comp htau),
    analyticGermOfFun y (b ∘ tau) (hbAt.comp htau), ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  have htauT : Tendsto tau (nhds y) (nhds x) := by
    simpa only [htauy] using htau.continuousAt.tendsto
  have hdecomp' := htauT.eventually hdecomp
  filter_upwards [hdecomp'] with p hp
  simpa [Function.comp_apply] using hp

/-- First-power analytic pair membership is likewise preserved by analytic
precomposition. -/
theorem AnalyticPairIdealMembershipAt.comp_analyticAt
    {f z s : E → ℝ} {x : E}
    (hmem : AnalyticPairIdealMembershipAt f z s x)
    {tau : F → E} {y : F}
    (htau : AnalyticAt ℝ tau y) (htauy : tau y = x) :
    AnalyticPairIdealMembershipAt
      (f ∘ tau) (z ∘ tau) (s ∘ tau) y := by
  rcases hmem with ⟨a, b, ha, hb, heq⟩
  have haAt : AnalyticAt ℝ a (tau y) := by simpa [htauy] using ha
  have hbAt : AnalyticAt ℝ b (tau y) := by simpa [htauy] using hb
  refine ⟨a ∘ tau, b ∘ tau, haAt.comp htau, hbAt.comp htau, ?_⟩
  have htauT : Tendsto tau (nhds y) (nhds x) := by
    simpa only [htauy] using htau.continuousAt.tendsto
  have heq' := htauT.eventually heq
  filter_upwards [heq'] with p hp
  simpa [Function.comp_apply] using hp

/-- Interchange the two scalar coordinates used as the last coordinate in
the lower and upper raw colon orders. -/
def sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
    {gamma beta : Fin 6}
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta :=
  ((p.1.1, p.2), p.1.2)

theorem analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
    {gamma beta : Fin 6} :
    AnalyticAt ℝ
      (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
        (gamma := gamma) (beta := beta)) 0 := by
  change AnalyticAt ℝ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
    ((p.1.1, p.2), p.1.2)) 0
  exact ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
    (analyticAt_snd.comp analyticAt_fst)

@[simp]
theorem sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero
    {gamma beta : Fin 6} :
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
      (gamma := gamma) (beta := beta) 0 = 0 := rfl

@[simp]
theorem sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_involutive
    {gamma beta : Fin 6}
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
      (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) = p := by
  rfl

/-! ## Pointwise coefficient identities -/

theorem sixNodeSignedEndpointUpperRawFactorNormalCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointUpperRawFactorNormalCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j p := by
  rfl

theorem sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j p := by
  rfl

theorem sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j p := by
  rfl

theorem sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
        lam base gamma beta pivot j p := by
  rfl

@[simp]
theorem sixNodeSignedEndpointLowerRawFactorNormalCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficient
        lam base gamma beta pivot j p := by
  rfl

@[simp]
theorem sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j p := by
  rfl

@[simp]
theorem sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j p := by
  rfl

@[simp]
theorem sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient_swap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (j : Fin 2)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
        lam base gamma beta pivot j
          (sixNodeSignedEndpointTwoFaceReturnCoefficientSwap p) =
      sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
        lam base gamma beta pivot j p := by
  rfl

/-! ## Transport of coefficient ideal membership -/

/-- Second-order affine-normal return membership in the lower raw order
implies the reflected upper statement. -/
theorem sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm_mem_sq_of_lower
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (j : Fin 2)
    (hlower :
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2 := by
  let lowerF := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          lam base gamma beta pivot j p
  let lowerU0 := sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    lam base gamma beta pivot 0
  let lowerU1 := sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    lam base gamma beta pivot 1
  have hfLower : AnalyticAt ℝ lowerF 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        hlam hdet henergy hdetNext henergyNext hfixed j).sub
      (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        hlam hdet henergy hdetNext j)
  have hU0Lower : AnalyticAt ℝ lowerU0 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      hlam hdet henergy hdetNext 0
  have hU1Lower : AnalyticAt ℝ lowerU1 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      hlam hdet henergy hdetNext 1
  have hlowerMem : AnalyticPairSquareMembershipAt
      lowerF lowerU0 lowerU1 0 := by
    refine ⟨hfLower, hU0Lower, hU1Lower, ?_⟩
    have hfEq : analyticGermOfFun 0 lowerF hfLower =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j := by
      apply Subtype.ext
      rfl
    have hU0Eq : analyticGermOfFun 0 lowerU0 hU0Lower =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext 0 := by
      apply Subtype.ext
      rfl
    have hU1Eq : analyticGermOfFun 0 lowerU1 hU1Lower =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext 1 := by
      apply Subtype.ext
      rfl
    rw [hfEq, hU0Eq, hU1Eq]
    simpa [sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal] using
      hlower
  have hupperMem := hlowerMem.comp_analyticAt
    analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero
  let upperF := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointUpperRawReturnedFactorNormalCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointUpperRawFactorNormalCoefficient
          lam base gamma beta pivot j p
  let upperU0 := sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    lam base gamma beta pivot 0
  let upperU1 := sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    lam base gamma beta pivot 1
  have hupperMem' : AnalyticPairSquareMembershipAt
      upperF upperU0 upperU1 0 := by
    simpa [lowerF, lowerU0, lowerU1, upperF, upperU0, upperU1,
      Function.comp_def] using hupperMem
  rcases hupperMem' with ⟨hfUpper, hU0Upper, hU1Upper, hmem⟩
  have hfEq : analyticGermOfFun 0 upperF hfUpper =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext henergyNext hfixed j := by
    apply Subtype.ext
    rfl
  have hU0Eq : analyticGermOfFun 0 upperU0 hU0Upper =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext 0 := by
    apply Subtype.ext
    rfl
  have hU1Eq : analyticGermOfFun 0 upperU1 hU1Upper =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext 1 := by
    apply Subtype.ext
    rfl
  rw [hfEq, hU0Eq, hU1Eq] at hmem
  simpa [sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal] using hmem

/-- First-order recovered-quadratic coefficient membership transports
through the same raw-coordinate involution. -/
theorem sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm_mem_of_lower
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (j : Fin 2)
    (hlower :
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) :
    sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext := by
  let lowerF := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
          lam base gamma beta pivot j p
  let lowerU0 := sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    lam base gamma beta pivot 0
  let lowerU1 := sixNodeSignedEndpointLowerRawFactorNormalCoefficient
    lam base gamma beta pivot 1
  have hfLower : AnalyticAt ℝ lowerF 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
        hlam hdet henergy hdetNext henergyNext hfixed j).sub
      (analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        hlam hdet henergy j)
  have hU0Lower : AnalyticAt ℝ lowerU0 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      hlam hdet henergy hdetNext 0
  have hU1Lower : AnalyticAt ℝ lowerU1 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      hlam hdet henergy hdetNext 1
  have hlowerMem : AnalyticPairIdealMembershipAt
      lowerF lowerU0 lowerU1 0 := by
    apply (analyticPairIdealMembershipAt_iff_mem_span
      hfLower hU0Lower hU1Lower).mpr
    have hfEq : analyticGermOfFun 0 lowerF hfLower =
        sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j := by
      apply Subtype.ext
      rfl
    have hU0Eq : analyticGermOfFun 0 lowerU0 hU0Lower =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext 0 := by
      apply Subtype.ext
      rfl
    have hU1Eq : analyticGermOfFun 0 lowerU1 hU1Lower =
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext 1 := by
      apply Subtype.ext
      rfl
    rw [hfEq, hU0Eq, hU1Eq]
    simpa [sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal] using
      hlower
  have hupperMem := hlowerMem.comp_analyticAt
    analyticAt_sixNodeSignedEndpointTwoFaceReturnCoefficientSwap
    sixNodeSignedEndpointTwoFaceReturnCoefficientSwap_zero
  let upperF := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
          lam base gamma beta pivot j p
  let upperU0 := sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    lam base gamma beta pivot 0
  let upperU1 := sixNodeSignedEndpointUpperRawFactorNormalCoefficient
    lam base gamma beta pivot 1
  have hupperMem' : AnalyticPairIdealMembershipAt
      upperF upperU0 upperU1 0 := by
    simpa [lowerF, lowerU0, lowerU1, upperF, upperU0, upperU1,
      Function.comp_def] using hupperMem
  have hfUpper : AnalyticAt ℝ upperF 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawReturnedQuadraticCoefficient
        hlam hdet henergy hdetNext henergyNext hfixed j).sub
      (analyticAt_sixNodeSignedEndpointUpperRawCurrentQuadraticCoefficient
        hlam hdet henergy j)
  have hU0Upper : AnalyticAt ℝ upperU0 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawFactorNormalCoefficient
      hlam hdet henergy hdetNext 0
  have hU1Upper : AnalyticAt ℝ upperU1 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawFactorNormalCoefficient
      hlam hdet henergy hdetNext 1
  have hmem := (analyticPairIdealMembershipAt_iff_mem_span
    hfUpper hU0Upper hU1Upper).mp hupperMem'
  have hfEq : analyticGermOfFun 0 upperF hfUpper =
      sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext henergyNext hfixed j := by
    apply Subtype.ext
    rfl
  have hU0Eq : analyticGermOfFun 0 upperU0 hU0Upper =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext 0 := by
    apply Subtype.ext
    rfl
  have hU1Eq : analyticGermOfFun 0 upperU1 hU1Upper =
      sixNodeSignedEndpointUpperRawFactorNormalCoefficientGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext 1 := by
    apply Subtype.ext
    rfl
  rw [hfEq, hU0Eq, hU1Eq] at hmem
  simpa [sixNodeSignedEndpointUpperRawFactorNormalCoefficientIdeal] using hmem

/-! ## One-sided pair adapter -/

/-- One lower-order coefficient calculation supplies both reflected
moving returned-normal square statements. -/
theorem sixNodeSignedEndpointRawIncrementGerms_mem_intrinsic_sq_pair_of_lowerClearedIdealMembership
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    sixNodeSignedEndpointLowerRawIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hgb
              hbaseGamma hbaseBeta) ^ 2 ∧
      sixNodeSignedEndpointUpperRawIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed hgb
              hbaseGamma hbaseBeta ∈
        (sixNodeSignedEndpointUpperRawIntrinsicNormalIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hgb
              hbaseGamma hbaseBeta) ^ 2 := by
  have hK :=
    sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm_mem_of_clearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hKcleared
  constructor
  · exact sixNodeSignedEndpointLowerRawIncrementGerm_mem_intrinsic_sq_of_coefficientIncrements
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma hbaseBeta
        horder hU hK
  · exact sixNodeSignedEndpointUpperRawIncrementGerm_mem_intrinsic_sq_of_coefficientIncrements
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma hbaseBeta
        horder
        (fun j ↦
          sixNodeSignedEndpointUpperRawFactorNormalCoefficientIncrementGerm_mem_sq_of_lower
            hlam hdet henergy hdetNext henergyNext hfixed j (hU j))
        (fun j ↦
          sixNodeSignedEndpointUpperRawQuadraticCoefficientIncrementGerm_mem_of_lower
            hlam hdet henergy hdetNext henergyNext hfixed j (hK j))

/-- Form of the preceding one-sided adapter. -/
theorem analyticPairSquareMembershipAt_sixNodeSignedEndpointRaw_pair_of_lowerClearedIdealMembership
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) :
    AnalyticPairSquareMembershipAt
        (fun p ↦
          sixNodeSignedEndpointLowerRawReturnedNormal
                lam base gamma beta pivot p -
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairSquareMembershipAt
        (fun p ↦
          sixNodeSignedEndpointUpperRawReturnedNormal
                lam base gamma beta pivot p -
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot) 0 := by
  obtain ⟨hlower, hupper⟩ :=
    sixNodeSignedEndpointRawIncrementGerms_mem_intrinsic_sq_pair_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  exact ⟨
    analyticPairSquareMembershipAt_sixNodeSignedEndpointLowerRaw_of_germ_mem
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta hlower,
    analyticPairSquareMembershipAt_sixNodeSignedEndpointUpperRaw_of_germ_mem
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta hupper⟩

end

end ProofProject
