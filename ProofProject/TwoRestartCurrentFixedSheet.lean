module

public import ProofProject.TwoRestartCurrentLocalReconstruction
public import ProofProject.SpectralEmbeddedFixedFace
public import ProofProject.TwoRestartCurrentIntrinsicAnalyticity

@[expose] public section


/-!
# The nonlinear current chart on its moving fixed sheet

These identities are parameter-local rather than restricted to the retained
point. They provide the fixed-sheet vanishing needed for the weighted Taylor division.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

/-- Scalar fixed-sheet state with free recovery coordinate. -/
def twoRestartCurrentFixedSheetState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) : TwoRestartState r :=
  scalarHopfStateJoin source.restart_ge_two a 0
    (source.germ.criticalB q) 0

/-- The scalar-to-factor translation sends every moving fixed-sheet point to
the advertised intrinsic factor base. -/
theorem twoRestartCurrentScalarToRawPhase_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) :
    twoRestartCurrentScalarToRawPhase source q
        (twoRestartCurrentFixedSheetState source q a) =
      twoRestartPhaseIntrinsicBase source q a := by
  apply Prod.ext
  · simp [twoRestartCurrentFixedSheetState,
      twoRestartCurrentScalarToRawPhase,
      twoRestartPhaseIntrinsicBase]
  · funext j
    simp [twoRestartCurrentFixedSheetState,
      twoRestartCurrentScalarToRawPhase,
      twoRestartPhaseIntrinsicBase,
      ScalarHopfLeadingGerm.equilibrium]

/-- On the source of the joint inverse chart, the current inverse recovers
an arbitrary displayed coefficient state. -/
theorem twoRestartCurrentPhaseCoordinateInverse_apply_map
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hc : (q, c) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartPhaseCoordinateMap source q c) = c := by
  let e := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
  have hleft := e.left_inv hc
  rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at hleft
  exact congrArg Prod.snd hleft

/-- The normalized nonlinear core encoder restricts exactly to the phase-`P`
weight on every regular moving fixed-sheet point inside the joint chart. -/
theorem twoRestartCurrentIntrinsicCoreChartToWeight_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hc : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime q
        (twoRestartPhaseIntrinsicBase source q a) =
      twoRestartPhasePWeight source q a := by
  let c := twoRestartPhaseCoefficientBase source q a
  have hmap : twoRestartPhaseCoordinateMap source q c =
      twoRestartPhaseIntrinsicBase source q a := by
    simpa only [c] using
      twoRestartPhaseCoordinateMap_base source hq a hdetQ
  change twoRestartPhaseCoefficientChartToWeight source q
      (twoRestartCurrentPhaseCoordinateInverse source hcoprime q
        (twoRestartPhaseIntrinsicBase source q a)) = _
  rw [← hmap,
    twoRestartCurrentPhaseCoordinateInverse_apply_map
      source hcoprime hc]
  exact twoRestartPhaseCoefficientChartToWeight_base source hq a

/-- The full specified nonlinear encoder restricts exactly to the core phase-`P`
face on every regular moving fixed-sheet point inside the joint chart. -/
theorem twoRestartCurrentIntrinsicChartToWeight_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hc : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicChartToWeight source hcoprime q
        (twoRestartCurrentFixedSheetState source q a) =
      source.coreFaceWeight (twoRestartPhasePWeight source q a) ∘
        twoRestartWeightIndexEquiv r := by
  have hy := twoRestartCurrentScalarToRawPhase_fixedSheet source q a
  have hcore := twoRestartCurrentIntrinsicCoreChartToWeight_fixedSheet
    source hcoprime hq hdetQ hc
  funext i
  change twoRestartCurrentIntrinsicChartToUncastWeight
      source hcoprime q (twoRestartCurrentFixedSheetState source q a)
        (twoRestartWeightIndexEquiv r i) = _
  rw [twoRestartCurrentIntrinsicChartToUncastWeight, hy, hcore]
  simp [twoRestartPhysicalRemainingMass,
    twoRestartCurrentFixedSheetState,
    SpectralElevatableHopfConfiguration.coreFaceWeight,
    appendZeroWeight]
  rfl

/-- In particular, the visible pivot of the nonlinear encoder agrees exactly
with phase `P` on the fixed sheet. -/
theorem twoRestartCurrentIntrinsicChartToWeight_fixedSheet_visible
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hc : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source) :
    twoRestartCurrentIntrinsicChartToWeight source hcoprime q
        (twoRestartCurrentFixedSheetState source q a)
        (spectralCoreSpectrumIndex (0 : Fin (r + 2))) =
      twoRestartPhasePWeight source q a 0 := by
  rw [twoRestartCurrentIntrinsicChartToWeight_fixedSheet
    source hcoprime hq hdetQ hc]
  rfl

/-- The displaced scalar phase-`Q` weight is the phase-`Q` weight of the
equality-factor package at that parameter. -/
theorem twoRestartPhaseQWeight_eq_factorWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (i : Fin (r + 2)) :
    scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i =
      (twoRestartScalarFactorAt source q hq).phaseWeightQ
        source.restart_ge_two a i := by
  simp only [scalarHopfPhaseWeightQ,
    ScalarEqualityFactorConfiguration.phaseWeightQ]
  rw [twoRestartScalarFactorAt_coreRoot source hq i,
    twoRestartScalarFactorAt_delta source hq]
  rfl

/-- The two-block core map fixes every positive regular phase-`P`
point on the moving fixed sheet. -/
theorem twoRestartCoreSquaredWeightReturn_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hPpos : ∀ i : Fin (r + 2),
      0 < twoRestartPhasePWeight source q a i)
    (hQpos : ∀ i : Fin (r + 2),
      0 < scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i)
    (hPzero : (source.P q).eval 0 ≠ 0)
    (hQzero : (source.Q q).eval 0 ≠ 0) :
    generalSquaredWeightMap r (source.germ.coreRoot q)
        (generalSquaredWeightMap r (source.germ.coreRoot q)
          (twoRestartPhasePWeight source q a)) =
      twoRestartPhasePWeight source q a := by
  let factor := twoRestartScalarFactorAt source q hq
  let data : PositiveScalarPhaseConfiguration r :=
    { factor := factor
      degree_ge_two := source.restart_ge_two
      recovery := a
      phaseP_pos := by
        intro i
        rw [← twoRestartPhasePWeight_eq_factorWeight source hq a i]
        exact hPpos i
      phaseQ_pos := by
        intro i
        rw [← twoRestartPhaseQWeight_eq_factorWeight source hq a i]
        exact hQpos i }
  have hroot : data.factor.coreRoot data.degree_ge_two =
      source.germ.coreRoot q := by
    funext i
    exact twoRestartScalarFactorAt_coreRoot source hq i
  have hP : data.factor.phaseWeightP data.degree_ge_two data.recovery =
      twoRestartPhasePWeight source q a := by
    funext i
    exact (twoRestartPhasePWeight_eq_factorWeight
      source hq a i).symm
  have hreturn := data.squaredWeightReturn_phaseP
    (by simpa [data, factor, twoRestartScalarFactorAt] using hPzero)
    (by simpa [data, factor, twoRestartScalarFactorAt] using hQzero)
  rw [hroot, hP] at hreturn
  exact hreturn

/-- The specified full-spectrum exact return fixes the same moving phase-`P`
point on the zero-external face. -/
theorem twoRestartExactSquaredWeightReturn_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hPpos : ∀ i : Fin (r + 2),
      0 < twoRestartPhasePWeight source q a i)
    (hQpos : ∀ i : Fin (r + 2),
      0 < scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i)
    (hPzero : (source.P q).eval 0 ≠ 0)
    (hQzero : (source.Q q).eval 0 ≠ 0) :
    spectralExactSquaredWeightReturn source q
        (source.coreFaceWeight (twoRestartPhasePWeight source q a) ∘
          twoRestartWeightIndexEquiv r) =
      source.coreFaceWeight (twoRestartPhasePWeight source q a) ∘
        twoRestartWeightIndexEquiv r := by
  let e := twoRestartWeightIndexEquiv r
  let core := twoRestartPhasePWeight source q a
  have hcore := twoRestartCoreSquaredWeightReturn_fixedSheet
    source hq hPpos hQpos hPzero hQzero
  unfold spectralExactSquaredWeightReturn
  rw [show source.spectrumAt q = source.uncastSpectrumAt q ∘ e by rfl,
    generalSquaredWeightMap_comp_equiv e,
    generalSquaredWeightMap_comp_equiv e]
  change generalSquaredWeightMap r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (generalSquaredWeightMap r
        (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
        (appendZeroWeight 2 core)) = appendZeroWeight 2 core
  rw [generalSquaredWeightMap_appendZeroWeight,
    generalSquaredWeightMap_appendZeroWeight, hcore]

end

end ProofProject
