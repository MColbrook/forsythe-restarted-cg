module

public import ProofProject.RestartFourExternalUvarovKernelBridge

@[expose] public section


/-!
# The external column in restart-four factor coordinates

The Uvarov calculation identifies the two returned monic-quartic jets with
the quotient kernels. This file performs the final polynomial assembly:
the two-block coefficient jets satisfy the differentiated factor identity with output coordinates exactly `(A_g,V_g)`. In
particular, no affine weight-normal coordinate is substituted for the
certificate's `(delta C,delta H)` basis.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-- The lower-coefficient jet of the returned `P`-phase quartic produced by
one probability insertion at the selected external node. -/
def restartFourActualReturnedCoreExternalJet
    (d : RestartFourAlgebraicData) (q : ℝ) (g : Fin 2) : ℝ[X] :=
  degreeFourMonicVariation
    (restartFourSelectedSpectrum d q)
    (restartFourEmbeddedWeightP d q (d.alpha q))
    (degreeFourExternalReturnedCoreDirection
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q (d.alpha q))
      (degreeFourExternalInsertionDirection
        (restartFourEmbeddedWeightP d q (d.alpha q))
        (restartFourSelectedExternalIndex g)) restartFourC)

/-- The lower-coefficient jet of the accompanying returned `Q`-phase
quartic, represented against the unnormalised intermediate measure. -/
def restartFourActualReturnedPartnerExternalJet
    (d : RestartFourAlgebraicData) (q : ℝ) (g : Fin 2) : ℝ[X] :=
  degreeFourMonicVariation
    (restartFourSelectedSpectrum d q)
    (degreeFourUnnormalizedNextWeight
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q (d.alpha q)))
    (degreeFourExternalReturnedPartnerDirection
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q (d.alpha q))
      (degreeFourExternalInsertionDirection
        (restartFourEmbeddedWeightP d q (d.alpha q))
        (restartFourSelectedExternalIndex g)) restartFourC)

/-- A certified tangent construction implies the named polynomial factor
identity.  This lemma repeats the uniqueness part of the construction once
at the stronger interface: it retains both the tangent-coordinate equality
and the divisibility identity needed by the actual-map derivative column. -/
theorem restartFourNamedFactorIdentity_of_construction
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hconstruction : IsRestartFourTangentConstruction d q a g) :
    restartFourPG d q a g * restartFourQ q +
        restartFourP * restartFourQG d q a g =
      C (d.tangent q a g 0) +
        C (restartFourNormalCoeff d q a g) *
          restartFourLPolynomial d q a +
        restartFourDelta d q *
          (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X) := by
  dsimp only [IsRestartFourTangentConstruction] at hconstruction
  rcases hconstruction with
    ⟨AP, BP, AQ, BQ, UP, UQ, KP, KQ, L,
      hPfactor, hBPdegree, hQfactor, hBQdegree,
      hUPidentity, hUQidentity, hKPidentity, hKQidentity,
      hLidentity, _hVC, hfactor⟩
  have hP := restartFourP_isMonicOfDegree
  have hQ := restartFourQ_isMonicOfDegree q
  have hBPdegree' : BP.degree < restartFourP.degree := by
    by_cases hBPzero : BP = 0
    · rw [hBPzero, degree_zero,
        degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
      exact WithBot.bot_lt_coe 4
    · rw [degree_eq_natDegree hBPzero,
        degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
      exact_mod_cast hBPdegree
  have hBQdegree' : BQ.degree < (restartFourQ q).degree := by
    by_cases hBQzero : BQ = 0
    · rw [hBQzero, degree_zero,
        degree_eq_natDegree hQ.monic.ne_zero, hQ.natDegree_eq]
      exact WithBot.bot_lt_coe 4
    · rw [degree_eq_natDegree hBQzero,
        degree_eq_natDegree hQ.monic.ne_zero, hQ.natDegree_eq]
      exact_mod_cast hBQdegree
  have hPunique := Polynomial.div_modByMonic_unique AP BP hP.monic
    ⟨by
      calc
        BP + restartFourP * AP = AP * restartFourP + BP := by ring
        _ = restartFourDelta d q := hPfactor.symm,
      hBPdegree'⟩
  have hQunique := Polynomial.div_modByMonic_unique AQ BQ hQ.monic
    ⟨by
      calc
        BQ + restartFourQ q * AQ = AQ * restartFourQ q + BQ := by ring
        _ = restartFourDelta d q := hQfactor.symm,
      hBQdegree'⟩
  have hBP : BP = restartFourBP d q := by
    simpa [restartFourBP] using hPunique.2.symm
  have hBQ : BQ = restartFourBQ d q := by
    simpa [restartFourBQ] using hQunique.2.symm
  have hlinear : C restartFourC * (X - C a) ≠ (0 : ℝ[X]) := by
    exact mul_ne_zero (by norm_num [restartFourC])
      (monic_X_sub_C a).ne_zero
  have hUP : UP = restartFourUP d q a := by
    rw [hBP] at hUPidentity
    apply mul_left_cancel₀ hlinear
    exact hUPidentity.trans (restartFourUP_identity hPa).symm
  have hUQ : UQ = restartFourUQ d q a := by
    rw [hBQ] at hUQidentity
    apply mul_left_cancel₀ hlinear
    exact hUQidentity.trans (restartFourUQ_identity hQa).symm
  have hkernel : X - C (restartFourExternalRoot d q g) ≠ (0 : ℝ[X]) :=
    (monic_X_sub_C (restartFourExternalRoot d q g)).ne_zero
  have hKP : KP = restartFourKP d q a g := by
    rw [hUP] at hKPidentity
    apply mul_left_cancel₀ hkernel
    exact hKPidentity.trans (restartFourKP_identity d q a g).symm
  have hKQ : KQ = restartFourKQ d q a g := by
    rw [hUQ] at hKQidentity
    apply mul_left_cancel₀ hkernel
    exact hKQidentity.trans (restartFourKQ_identity d q a g).symm
  have hL : L = restartFourLPolynomial d q a := by
    apply mul_left_cancel₀ (monic_X_sub_C a).ne_zero
    exact hLidentity.trans (restartFourLPolynomial_identity d q a).symm
  rw [hKP, hKQ, hL] at hfactor
  change restartFourPG d q a g * restartFourQ q +
      restartFourP * restartFourQG d q a g -
        C (d.tangent q a g 0) -
        C (restartFourNormalCoeff d q a g) *
          restartFourLPolynomial d q a =
      restartFourDelta d q *
        (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X) at hfactor
  linear_combination hfactor

/-- The newest actual-map derivative bridge. At the certified
critical fixed-sheet point, the two returned canonical quartic variations
obey linearised in the `(delta C,delta H,U)` basis. Its
external column is exactly `(V_g,A_g)`, with `V_g` the three certificate
coordinates and `A_g = restartFourNormalCoeff`. -/
theorem restartFourActualReturnedExternalJet_factorIdentity_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourActualReturnedCoreExternalJet d q g * restartFourQ q +
        restartFourP * restartFourActualReturnedPartnerExternalJet d q g =
      C (d.tangent q (d.alpha q) g 0) +
        C (restartFourNormalCoeff d q (d.alpha q) g) *
          restartFourLPolynomial d q (d.alpha q) +
        restartFourDelta d q *
          (C (d.tangent q (d.alpha q) g 1) +
            C (d.tangent q (d.alpha q) g 2) * X) := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨_hminus, _hplus, _hfactor, halphaMem, _hcritical,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hdata := hdenom (d.alpha q) halphaMem g
  have hfactor := restartFourNamedFactorIdentity_of_construction
    hdata.2.1 hdata.2.2.1 hdata.2.2.2
  rw [restartFourActualReturnedCoreExternalJet,
    restartFourMonicVariation_returnedCore_externalInsertion_eq_KP_of_certificate
      hd hq g,
    restartFourActualReturnedPartnerExternalJet,
    restartFourMonicVariation_returnedPartner_externalInsertion_eq_KQ_of_certificate
      hd hq g]
  simpa [restartFourPG, restartFourQG] using hfactor

end

end ProofProject
