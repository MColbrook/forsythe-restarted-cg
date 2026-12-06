module

public import ProofProject.TwoRestartFactorHMonic
public import ProofProject.TwoRestartPhasePartnerAnalyticity

@[expose] public section


/-!
# The arbitrary-restart coefficient-to-factor map

This is the nonlinear map `(a,A) ↦ (a,U,C,H)` from the two-restart expansion. Its outgoing
phase is the actual canonical squared-weight partner, not an independent
polynomial variable.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The raw intrinsic factor state of the displayed fixed `P` sheet. -/
def twoRestartPhaseIntrinsicBase
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) : TwoRestartPhaseFactorState r :=
  (a, fun j ↦
    if j.1 = 0 then 0
    else if j.1 = 1 then source.C0
    else (scalarHopfH source.removedRoot q).coeff (j.1 - 2))

/-- The actual incoming coefficient polynomial. -/
def twoRestartPhaseIncomingPolynomial
    {r : ℕ} (c : TwoRestartPhaseCoefficientState r) : ℝ[X] :=
  generalMonicPolynomial r c.2

/-- The actual outgoing canonical partner of a coefficient state. -/
def twoRestartPhaseCoefficientPartner
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) : ℝ[X] :=
  twoRestartPhasePartnerPolynomial source q c.1
    (twoRestartPhaseIncomingPolynomial c)

/-- The nonlinear phase-coordinate map `(a,A) ↦ (a,U,C,H)`. -/
def twoRestartPhaseCoordinateMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) :
    TwoRestartPhaseFactorState r :=
  (c.1, twoRestartPhaseFactorCoordinates source.restart_ge_two
    (scalarHopfDelta source.germ.coreRoot q) c.1
    (twoRestartPhaseIncomingPolynomial c)
    (twoRestartPhaseCoefficientPartner source q c))

@[simp] theorem twoRestartPhaseCoefficientBase_incoming
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhaseIncomingPolynomial
        (twoRestartPhaseCoefficientBase source q a) = source.P q := by
  exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
    (source.P_monic_on q hq)

/-- The exact quotient/remainder pair at the displayed fixed sheet. -/
theorem twoRestartPhaseFactor_fixedSheet_quotient_remainder
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhaseFactorQuotient
        (scalarHopfDelta source.germ.coreRoot q) a
        (source.P q) (source.Q q) =
          (X - C a) * scalarHopfH source.removedRoot q ∧
      twoRestartPhaseFactorRemainder
        (scalarHopfDelta source.germ.coreRoot q) a
        (source.P q) (source.Q q) = source.C0 • (X - C a) := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let H := scalarHopfH source.removedRoot q
  let quotient : ℝ[X] := (X - C a) * H
  let remainder : ℝ[X] := source.C0 • (X - C a)
  have hDelta : IsMonicOfDegree Delta (r + 2) := by
    dsimp only [Delta]
    rw [← twoRestartScalarFactorAt_delta source hq]
    exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  have hpq : source.P q * source.Q q = Delta * H + C source.C0 := by
    have h := source.factorization_on q hq
    dsimp only [Delta, H]
    linear_combination h
  have hdecomp : remainder + Delta * quotient =
      twoRestartPhaseFactorProduct a (source.P q) (source.Q q) := by
    dsimp only [remainder, quotient]
    rw [twoRestartPhaseFactorProduct,
      show (X - C a) * source.P q * source.Q q =
          (X - C a) * (source.P q * source.Q q) by ring,
      hpq]
    simp only [smul_eq_C_mul]
    ring
  have hdegree : remainder.degree < Delta.degree := by
    have hrdeg : remainder.natDegree ≤ 1 := by
      dsimp only [remainder]
      exact (natDegree_smul_le _ _).trans
        (natDegree_X_sub_C_le a)
    rw [degree_eq_natDegree hDelta.monic.ne_zero,
      hDelta.natDegree_eq]
    by_cases hz : remainder = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz]
      exact_mod_cast hrdeg.trans_lt (by omega : 1 < r + 2)
  have hu := div_modByMonic_unique quotient remainder hDelta.monic
    ⟨hdecomp, hdegree⟩
  simpa [twoRestartPhaseFactorQuotient,
    twoRestartPhaseFactorRemainder, quotient, remainder, Delta, H]
    using hu

/-- The factor coordinates take their advertised fixed-sheet values. -/
theorem twoRestartPhaseFactor_fixedSheet_coordinates
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ) :
    twoRestartPhaseFactorCoordinates source.restart_ge_two
        (scalarHopfDelta source.germ.coreRoot q) a
        (source.P q) (source.Q q) =
      (twoRestartPhaseIntrinsicBase source q a).2 := by
  have hqr := twoRestartPhaseFactor_fixedSheet_quotient_remainder
    source hq a
  have hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) a (source.P q) (source.Q q) = 0 := by
    rw [twoRestartPhaseFactorU, hqr.1]
    simp
  have hC : twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) a (source.P q) (source.Q q) =
        source.C0 := by
    rw [twoRestartPhaseFactorC, hqr.2]
    simp [smul_eq_C_mul]
  have hH : twoRestartPhaseFactorH
      (scalarHopfDelta source.germ.coreRoot q) a (source.P q) (source.Q q) =
        scalarHopfH source.removedRoot q := by
    rw [twoRestartPhaseFactorH, hqr.1]
    exact mul_divByMonic_cancel_left _ (monic_X_sub_C a)
  funext j
  simp only [twoRestartPhaseFactorCoordinates,
    twoRestartPhaseIntrinsicBase]
  split_ifs with h0 h1
  · exact hU
  · exact hC
  · rw [hH]

/-- The nonlinear coordinate map has the exact displayed base. -/
theorem twoRestartPhaseCoordinateMap_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0) :
    twoRestartPhaseCoordinateMap source q
        (twoRestartPhaseCoefficientBase source q a) =
      twoRestartPhaseIntrinsicBase source q a := by
  have hincoming :=
    twoRestartPhaseCoefficientBase_incoming source hq a
  have hpartner : twoRestartPhaseCoefficientPartner source q
      (twoRestartPhaseCoefficientBase source q a) = source.Q q := by
    rw [twoRestartPhaseCoefficientPartner, hincoming]
    exact twoRestartPhasePartnerPolynomial_P_eq_Q
      source hq a hdetQ
  apply Prod.ext
  · rfl
  · rw [twoRestartPhaseCoordinateMap, hincoming, hpartner]
    simp only [twoRestartPhaseCoefficientBase]
    exact twoRestartPhaseFactor_fixedSheet_coordinates source hq a

/-- The retained positive `Q` phase supplies the nonsingular partner Gram
matrix required at the source base. -/
theorem twoRestartPhasePartner_base_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (finiteMomentGram r (source.germ.coreRoot source.parameter)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot
        source.parameter (source.germ.recovery source.parameter))).det ≠ 0 := by
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (source.germ.coreRoot source.parameter)
    (scalarHopfPhaseWeightQ source.P source.germ.coreRoot
      source.parameter (source.germ.recovery source.parameter))
    (Fin.castAdd 2)
  · exact (source.coreRoot_injective_on source.parameter source.parameter_mem).comp
      (Fin.castAdd_injective r 2)
  · exact fun i ↦ (source.phaseQ_pos i).le
  · exact fun j ↦ source.phaseQ_pos _

end

end ProofProject
