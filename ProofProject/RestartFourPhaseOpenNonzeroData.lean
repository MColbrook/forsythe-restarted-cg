module

public import ProofProject.RestartFourPhaseOpenAnalyticPackage

@[expose] public section


/-!
# Open nonvanishing data for a restart-four phase block
-/

namespace ProofProject

noncomputable section

/-- The scalar nonvanishing conditions transported by the open analytic
package.  Core-root injectivity is handled separately through the certified
parameter interval. -/
structure RestartFourPhaseOpenNonzeroData
    (d : RestartFourAlgebraicData)
    (qc : RestartFourParameterCoefficientState) : Prop where
  incomingEval : ∀ i : Fin 6, restartFourPhaseIncomingEval d qc i ≠ 0
  incomingRawSum : restartFourPhaseIncomingRawSum d qc ≠ 0
  incomingWeightDet : restartFourPhaseIncomingWeightDet d qc ≠ 0
  incomingRawDet : restartFourPhaseIncomingRawDet d qc ≠ 0
  partnerRawDet : restartFourPhasePartnerRawDet d qc ≠ 0
  partnerEval : ∀ i : Fin 6, restartFourPhasePartnerEval d qc i ≠ 0
  explicitFactorC : restartFourPhaseExplicitFactorC d qc ≠ 0
  incomingEnergy : restartFourPhaseIncomingEnergy d qc ≠ 0
  incomingZeroEval : restartFourPhaseIncomingZeroEval d qc ≠ 0

theorem RestartFourPhaseOpenAnalyticData.eventually_nonzero
    {d : RestartFourAlgebraicData}
    {p : RestartFourParameterCoefficientState}
    (ha : RestartFourPhaseOpenAnalyticData d p)
    (hb : RestartFourPhaseOpenNonzeroData d p) :
    ∀ᶠ qc in nhds p, RestartFourPhaseOpenNonzeroData d qc := by
  have heval : ∀ᶠ qc in nhds p,
      ∀ i : Fin 6, restartFourPhaseIncomingEval d qc i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (ha.incomingEval i).continuousAt.eventually_ne (hb.incomingEval i)
  have hpartnerEval : ∀ᶠ qc in nhds p,
      ∀ i : Fin 6, restartFourPhasePartnerEval d qc i ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (ha.partnerEval i).continuousAt.eventually_ne (hb.partnerEval i)
  filter_upwards [heval,
      ha.incomingRawSum.continuousAt.eventually_ne hb.incomingRawSum,
      ha.incomingWeightDet.continuousAt.eventually_ne hb.incomingWeightDet,
      ha.incomingRawDet.continuousAt.eventually_ne hb.incomingRawDet,
      ha.partnerRawDet.continuousAt.eventually_ne hb.partnerRawDet,
      hpartnerEval,
      ha.explicitFactorC.continuousAt.eventually_ne hb.explicitFactorC,
      ha.incomingEnergy.continuousAt.eventually_ne hb.incomingEnergy,
      ha.incomingZeroEval.continuousAt.eventually_ne hb.incomingZeroEval] with
      qc h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

end

end ProofProject
