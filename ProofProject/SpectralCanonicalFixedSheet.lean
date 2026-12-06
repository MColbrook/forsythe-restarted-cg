module

public import ProofProject.SpectralElevatedRootFactorGerm
public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


/-!
# The arbitrary-degree canonical fixed sheet

This module gives the exact algebra for the scalar
configuration. The two positive barycentric phases are recognized as the
canonical monic degree-`r` phases, and one monic squared-weight step
interchanges them exactly. On the usual nonzero-at-the-origin locus the
same identities hold for `generalSquaredWeightMap`.

This is the first unconditional part of the shadow-realization chain;
the local coprime chart, uniform rescaling, Hopf orbit, and exact shadow are
separate obligations.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Pointwise numerator identity behind linearization in the `P` phase. -/
theorem PositiveScalarPhaseConfiguration.phaseP_weighted_square_eq
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r)
    (i : Fin (r + 2)) :
    data.factor.phaseWeightP data.degree_ge_two data.recovery i *
        data.factor.P.eval
            (data.factor.coreRoot data.degree_ge_two i) ^ 2 =
      data.factor.C0 *
        data.factor.phaseWeightQ data.degree_ge_two data.recovery i := by
  rw [ScalarEqualityFactorConfiguration.phaseWeightP,
    ScalarEqualityFactorConfiguration.phaseWeightQ,
    ← data.factor.coreRoot_product_eq_C0 data.degree_ge_two i]
  ring

/-- Pointwise numerator identity behind linearization in the `Q` phase. -/
theorem PositiveScalarPhaseConfiguration.phaseQ_weighted_square_eq
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r)
    (i : Fin (r + 2)) :
    data.factor.phaseWeightQ data.degree_ge_two data.recovery i *
        data.factor.Q.eval
            (data.factor.coreRoot data.degree_ge_two i) ^ 2 =
      data.factor.C0 *
        data.factor.phaseWeightP data.degree_ge_two data.recovery i := by
  rw [ScalarEqualityFactorConfiguration.phaseWeightP,
    ScalarEqualityFactorConfiguration.phaseWeightQ,
    ← data.factor.coreRoot_product_eq_C0 data.degree_ge_two i]
  ring

/-- The monic residual energy of the `P` phase is exactly the sheet
constant. -/
theorem PositiveScalarPhaseConfiguration.phaseP_canonicalMonicEnergy
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    canonicalMonicEnergy r
        (data.factor.coreRoot data.degree_ge_two)
        (data.factor.phaseWeightP data.degree_ge_two data.recovery) =
      data.factor.C0 := by
  unfold canonicalMonicEnergy
  rw [← data.P_eq_canonicalMonicPolynomial]
  calc
    (∑ i : Fin (r + 2),
        data.factor.phaseWeightP data.degree_ge_two data.recovery i *
          data.factor.P.eval
            (data.factor.coreRoot data.degree_ge_two i) ^ 2) =
        ∑ i : Fin (r + 2), data.factor.C0 *
          data.factor.phaseWeightQ data.degree_ge_two data.recovery i := by
            apply Finset.sum_congr rfl
            intro i _hi
            exact data.phaseP_weighted_square_eq i
    _ = data.factor.C0 * ∑ i : Fin (r + 2),
          data.factor.phaseWeightQ data.degree_ge_two data.recovery i := by
            rw [Finset.mul_sum]
    _ = data.factor.C0 := by
      rw [data.factor.phaseWeightQ_sum_eq_one, mul_one]

/-- The monic residual energy of the `Q` phase is exactly the sheet
constant. -/
theorem PositiveScalarPhaseConfiguration.phaseQ_canonicalMonicEnergy
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    canonicalMonicEnergy r
        (data.factor.coreRoot data.degree_ge_two)
        (data.factor.phaseWeightQ data.degree_ge_two data.recovery) =
      data.factor.C0 := by
  unfold canonicalMonicEnergy
  rw [← data.Q_eq_canonicalMonicPolynomial]
  calc
    (∑ i : Fin (r + 2),
        data.factor.phaseWeightQ data.degree_ge_two data.recovery i *
          data.factor.Q.eval
            (data.factor.coreRoot data.degree_ge_two i) ^ 2) =
        ∑ i : Fin (r + 2), data.factor.C0 *
          data.factor.phaseWeightP data.degree_ge_two data.recovery i := by
            apply Finset.sum_congr rfl
            intro i _hi
            exact data.phaseQ_weighted_square_eq i
    _ = data.factor.C0 * ∑ i : Fin (r + 2),
          data.factor.phaseWeightP data.degree_ge_two data.recovery i := by
            rw [Finset.mul_sum]
    _ = data.factor.C0 := by
      rw [data.factor.phaseWeightP_sum_eq_one, mul_one]

/-- One canonical monic squared-weight step sends the `P` phase exactly to
the `Q` phase. -/
theorem PositiveScalarPhaseConfiguration.monicSquaredWeightMap_phaseP
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    generalMonicSquaredWeightMap r
        (data.factor.coreRoot data.degree_ge_two)
        (data.factor.phaseWeightP data.degree_ge_two data.recovery) =
      data.factor.phaseWeightQ data.degree_ge_two data.recovery := by
  funext i
  unfold generalMonicSquaredWeightMap
  rw [← data.P_eq_canonicalMonicPolynomial,
    data.phaseP_weighted_square_eq,
    data.phaseP_canonicalMonicEnergy]
  exact mul_div_cancel_left₀ _ (ne_of_gt data.factor.C0_pos)

/-- One canonical monic squared-weight step sends the `Q` phase exactly to
the `P` phase. -/
theorem PositiveScalarPhaseConfiguration.monicSquaredWeightMap_phaseQ
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r) :
    generalMonicSquaredWeightMap r
        (data.factor.coreRoot data.degree_ge_two)
        (data.factor.phaseWeightQ data.degree_ge_two data.recovery) =
      data.factor.phaseWeightP data.degree_ge_two data.recovery := by
  funext i
  unfold generalMonicSquaredWeightMap
  rw [← data.Q_eq_canonicalMonicPolynomial,
    data.phaseQ_weighted_square_eq,
    data.phaseQ_canonicalMonicEnergy]
  exact mul_div_cancel_left₀ _ (ne_of_gt data.factor.C0_pos)

/-- Linearization in the normalized-residual presentation used by the exact
canonical dynamics. -/
theorem PositiveScalarPhaseConfiguration.squaredWeightMap_phaseP
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r)
    (hzero : data.factor.P.eval 0 ≠ 0) :
    generalSquaredWeightMap r
        (data.factor.coreRoot data.degree_ge_two)
        (data.factor.phaseWeightP data.degree_ge_two data.recovery) =
      data.factor.phaseWeightQ data.degree_ge_two data.recovery := by
  rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap]
  · exact data.monicSquaredWeightMap_phaseP
  · rw [← data.P_eq_canonicalMonicPolynomial]
    exact hzero

/-- The reverse half of linearization in the normalized-residual presentation. -/
theorem PositiveScalarPhaseConfiguration.squaredWeightMap_phaseQ
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r)
    (hzero : data.factor.Q.eval 0 ≠ 0) :
    generalSquaredWeightMap r
        (data.factor.coreRoot data.degree_ge_two)
        (data.factor.phaseWeightQ data.degree_ge_two data.recovery) =
      data.factor.phaseWeightP data.degree_ge_two data.recovery := by
  rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap]
  · exact data.monicSquaredWeightMap_phaseQ
  · rw [← data.Q_eq_canonicalMonicPolynomial]
    exact hzero

/-- The exact two-block fixed-sheet identity. -/
theorem PositiveScalarPhaseConfiguration.squaredWeightReturn_phaseP
    {r : ℕ} (data : PositiveScalarPhaseConfiguration r)
    (hPzero : data.factor.P.eval 0 ≠ 0)
    (hQzero : data.factor.Q.eval 0 ≠ 0) :
    generalSquaredWeightMap r
        (data.factor.coreRoot data.degree_ge_two)
        (generalSquaredWeightMap r
          (data.factor.coreRoot data.degree_ge_two)
          (data.factor.phaseWeightP data.degree_ge_two data.recovery)) =
      data.factor.phaseWeightP data.degree_ge_two data.recovery := by
  rw [data.squaredWeightMap_phaseP hPzero,
    data.squaredWeightMap_phaseQ hQzero]

/-! ## specialization -/

/-- Every configuration already contains an exact monic
two-cycle on its positive core fixed sheet. -/
theorem SpectralElevatableHopfConfiguration.coreMonicSquaredWeightReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    let phase := source.positiveScalarPhaseAtParameter
    generalMonicSquaredWeightMap r
        (phase.factor.coreRoot phase.degree_ge_two)
        (generalMonicSquaredWeightMap r
          (phase.factor.coreRoot phase.degree_ge_two)
          (phase.factor.phaseWeightP phase.degree_ge_two phase.recovery)) =
      phase.factor.phaseWeightP phase.degree_ge_two phase.recovery := by
  dsimp only
  rw [source.positiveScalarPhaseAtParameter.monicSquaredWeightMap_phaseP,
    source.positiveScalarPhaseAtParameter.monicSquaredWeightMap_phaseQ]

/-- The normalized exact two-cycle follows whenever the two phase
polynomials are nonzero at the normalization origin. -/
theorem SpectralElevatableHopfConfiguration.coreSquaredWeightReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hPzero : (source.P source.parameter).eval 0 ≠ 0)
    (hQzero : (source.Q source.parameter).eval 0 ≠ 0) :
    let phase := source.positiveScalarPhaseAtParameter
    generalSquaredWeightMap r
        (phase.factor.coreRoot phase.degree_ge_two)
        (generalSquaredWeightMap r
          (phase.factor.coreRoot phase.degree_ge_two)
          (phase.factor.phaseWeightP phase.degree_ge_two phase.recovery)) =
      phase.factor.phaseWeightP phase.degree_ge_two phase.recovery := by
  dsimp only
  apply source.positiveScalarPhaseAtParameter.squaredWeightReturn_phaseP
  · simpa [SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using hPzero
  · simpa [SpectralElevatableHopfConfiguration.positiveScalarPhaseAtParameter,
      SpectralElevatableHopfConfiguration.scalarFactorAtParameter]
      using hQzero

end

end ProofProject
