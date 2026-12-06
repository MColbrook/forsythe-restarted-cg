module

public import ProofProject.TwoRestartGenericExternalUvarov
public import ProofProject.SpectralCanonicalFixedSheet
public import ProofProject.TwoRestartCurrentPuncturedRegularTube
public import ProofProject.SpectralParametricKernelZeroSlice
public import ProofProject.GeneralMonicScaling
public import ProofProject.TwoRestartCurrentParametricExternalMultiplierJet

@[expose] public section


/-!
# The arbitrary-restart external Uvarov phase column

This file transports the degree-uniform Uvarov moment calculation through
the finite-mass normalization and the coefficient chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 8000000

variable {ι : Type*} [Fintype ι]

/-- The unnormalized shape after two degree-`r` monic squared-weight
blocks. -/
def twoRestartUnnormalizedReturnShape
    (r : ℕ) (lam w : ι → ℝ) : ι → ℝ :=
  let P := canonicalMonicPolynomial r lam w
  let raw := twoRestartUnnormalizedNextWeight r lam w
  let Q := canonicalMonicPolynomial r lam raw
  fun i ↦ w i * (P.eval (lam i) * Q.eval (lam i)) ^ 2

/-- Product-rule derivative of one unnormalized monic squared-weight
block, uniformly in the degree. -/
theorem hasDerivAt_twoRestartUnnormalizedNextWeight_affineLine
    {r : ℕ} {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    HasDerivAt
      (fun s ↦ twoRestartUnnormalizedNextWeight r lam
        (fun i ↦ w i + s * z i))
      (twoRestartUnnormalizedNextWeightVariation r lam w z) 0 := by
  apply hasDerivAt_pi.2
  intro i
  have hcoord : HasDerivAt (fun s : ℝ ↦ w i + s * z i) (z i) 0 := by
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  let line : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z j)).const_add (w j)
  have hpolyDiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (canonicalMonicPolynomial r lam v).eval (lam i)) w :=
    (analyticAt_canonicalMonicPolynomial_eval r lam hdet
      (lam i)).differentiableAt
  have hpoly : HasDerivAt
      (fun s ↦ (canonicalMonicPolynomial r lam (line s)).eval (lam i))
      ((twoRestartGeneralMonicVariation r lam w z).eval (lam i)) 0 := by
    have hcomp := hpolyDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    rw [fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation
      r lam hdet (lam i)] at hcomp
    exact hcomp
  have hprod := hcoord.mul (hpoly.pow 2)
  have heq :
      (fun s ↦ twoRestartUnnormalizedNextWeight r lam
        (fun j ↦ w j + s * z j) i) =
      (fun s ↦ (w i + s * z i) *
        (canonicalMonicPolynomial r lam (line s)).eval (lam i) ^ 2) := by
    rfl
  apply (hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ congrFun heq s)).congr_deriv
  simp [twoRestartUnnormalizedNextWeightVariation, line]
  ring

/-- Product-rule derivative of the unnormalized two-block shape. -/
theorem hasDerivAt_twoRestartUnnormalizedReturnShape_affineLine
    {r : ℕ} {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetRaw : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0) :
    let P := canonicalMonicPolynomial r lam w
    let p := twoRestartGeneralMonicVariation r lam w z
    let raw := twoRestartUnnormalizedNextWeight r lam w
    let zraw := twoRestartUnnormalizedNextWeightVariation r lam w z
    let Q := canonicalMonicPolynomial r lam raw
    let q := twoRestartGeneralMonicVariation r lam raw zraw
    HasDerivAt
      (fun s ↦ twoRestartUnnormalizedReturnShape r lam
        (fun i ↦ w i + s * z i))
      (fun i ↦ z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
        2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
          (p.eval (lam i) * Q.eval (lam i) +
            P.eval (lam i) * q.eval (lam i))) 0 := by
  dsimp only
  let rawCurve : ℝ → ι → ℝ := fun s ↦
    twoRestartUnnormalizedNextWeight r lam
      (fun i ↦ w i + s * z i)
  let raw := twoRestartUnnormalizedNextWeight r lam w
  let zraw := twoRestartUnnormalizedNextWeightVariation r lam w z
  have hraw : HasDerivAt rawCurve zraw 0 := by
    simpa [rawCurve, zraw] using
      hasDerivAt_twoRestartUnnormalizedNextWeight_affineLine
        (lam := lam) (w := w) (z := z) hdet
  apply hasDerivAt_pi.2
  intro i
  let P := canonicalMonicPolynomial r lam w
  let p := twoRestartGeneralMonicVariation r lam w z
  let Q := canonicalMonicPolynomial r lam raw
  let q := twoRestartGeneralMonicVariation r lam raw zraw
  have hcoord : HasDerivAt (fun s : ℝ ↦ w i + s * z i) (z i) 0 := by
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  let line : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z j)).const_add (w j)
  have hPdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (canonicalMonicPolynomial r lam v).eval (lam i)) w :=
    (analyticAt_canonicalMonicPolynomial_eval r lam hdet
      (lam i)).differentiableAt
  have hP : HasDerivAt
      (fun s ↦ (canonicalMonicPolynomial r lam (line s)).eval (lam i))
      (p.eval (lam i)) 0 := by
    have hcomp := hPdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    rw [fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation
      r lam hdet (lam i)] at hcomp
    exact hcomp
  have hQdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (canonicalMonicPolynomial r lam v).eval (lam i)) raw :=
    (analyticAt_canonicalMonicPolynomial_eval r lam hdetRaw
      (lam i)).differentiableAt
  have hQ : HasDerivAt
      (fun s ↦ (canonicalMonicPolynomial r lam (rawCurve s)).eval (lam i))
      (q.eval (lam i)) 0 := by
    have hcomp := hQdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hraw (by simp [rawCurve, raw])
    rw [fderiv_canonicalMonicPolynomial_eval_apply_eq_generalVariation
      r lam hdetRaw (lam i)] at hcomp
    exact hcomp
  have hshape := hcoord.mul ((hP.mul hQ).pow 2)
  have heq :
      (fun s ↦ twoRestartUnnormalizedReturnShape r lam
        (fun j ↦ w j + s * z j) i) =
      (fun s ↦ (w i + s * z i) *
        ((canonicalMonicPolynomial r lam (line s)).eval (lam i) *
          (canonicalMonicPolynomial r lam (rawCurve s)).eval (lam i)) ^ 2) := by
    rfl
  apply (hshape.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ congrFun heq s)).congr_deriv
  simp [rawCurve, raw, zraw, line, p, q]
  ring

/-! ## fixed-sheet specialization -/

/-- The selected `P` phase on the uncast core-plus-two-external support. -/
def twoRestartExternalBaseWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) : TwoRestartUncastWeight r :=
  source.coreFaceWeight (twoRestartPhasePWeight source q a)

/-- The full-support index of the selected external mode. -/
def twoRestartUncastExternalIndex {r : ℕ} (g : Fin 2) :
    Fin ((r + 2) + 2) :=
  Fin.natAdd (r + 2) g

@[simp] theorem twoRestartExternalBaseWeight_core
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (i : Fin (r + 2)) :
    twoRestartExternalBaseWeight source q a (Fin.castAdd 2 i) =
      twoRestartPhasePWeight source q a i := by
  simp [twoRestartExternalBaseWeight,
    SpectralElevatableHopfConfiguration.coreFaceWeight]

@[simp] theorem twoRestartExternalBaseWeight_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) :
    twoRestartExternalBaseWeight source q a
        (twoRestartUncastExternalIndex g) = 0 := by
  simp [twoRestartExternalBaseWeight,
    twoRestartUncastExternalIndex,
    SpectralElevatableHopfConfiguration.coreFaceWeight]

@[simp] theorem twoRestartUncastSpectrumAt_core
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (i : Fin (r + 2)) :
    source.uncastSpectrumAt q (Fin.castAdd 2 i) =
      source.germ.coreRoot q i := by
  simp [SpectralElevatableHopfConfiguration.uncastSpectrumAt]

@[simp] theorem twoRestartUncastSpectrumAt_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (g : Fin 2) :
    source.uncastSpectrumAt q (twoRestartUncastExternalIndex g) =
      source.germ.externalRoot q g := by
  simp [SpectralElevatableHopfConfiguration.uncastSpectrumAt,
    twoRestartUncastExternalIndex]

/-- Canonical recognition of the incoming monic phase on the full support. -/
theorem twoRestartCanonicalMonicPolynomial_externalBaseWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0) :
    canonicalMonicPolynomial r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a) = source.P q := by
  rw [show source.uncastSpectrumAt q =
      Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q) by rfl,
    twoRestartExternalBaseWeight,
    SpectralElevatableHopfConfiguration.coreFaceWeight,
    canonicalMonicPolynomial_appendZeroWeight]
  let data := twoRestartScalarFactorAt source q hq
  have horth : ∀ j : Fin r,
      ∑ i, twoRestartPhasePWeight source q a i *
          (source.P q).eval (source.germ.coreRoot q i) *
            source.germ.coreRoot q i ^ (j : ℕ) = 0 := by
    intro j
    have hd := data.phaseWeightP_orthogonal source.restart_ge_two a j
    have hPfield : data.P = source.P q := rfl
    rw [hPfield] at hd
    simpa only [data,
      twoRestartPhasePWeight_eq_factorWeight source hq a,
      twoRestartScalarFactorAt_coreRoot] using hd
  exact (eq_canonicalMonicPolynomial_of_monic_orthogonal
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four) hdetP
      (source.P_monic_on q hq) horth).symm

/-- The first unnormalized block is exactly `C0` times the embedded `Q`
phase. -/
theorem twoRestartUnnormalizedNextWeight_externalBaseWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0) :
    twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a) =
      fun i ↦ source.C0 * source.coreFaceWeight
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) i := by
  let data := twoRestartScalarFactorAt source q hq
  have hP := twoRestartCanonicalMonicPolynomial_externalBaseWeight
    source hq a hdetP
  funext i
  refine Fin.addCases (motive := fun i ↦
    twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a) i =
      source.C0 * source.coreFaceWeight
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) i) ?_ ?_ i
  · intro j
    simp only [twoRestartUnnormalizedNextWeight,
      twoRestartExternalBaseWeight_core,
      twoRestartUncastSpectrumAt_core,
      SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight_left]
    rw [hP]
    have hprod := data.coreRoot_product_eq_C0 source.restart_ge_two j
    rw [twoRestartScalarFactorAt_coreRoot] at hprod
    change (source.P q).eval (source.germ.coreRoot q j) *
        (source.Q q).eval (source.germ.coreRoot q j) = source.C0 at hprod
    simp only [twoRestartPhasePWeight, scalarHopfPhaseWeightP,
      scalarHopfPhaseWeightQ]
    rw [← hprod]
    ring
  · intro g
    simp [twoRestartUnnormalizedNextWeight,
      twoRestartExternalBaseWeight,
      SpectralElevatableHopfConfiguration.coreFaceWeight]

/-- Canonical recognition of the partner monic phase from the first
unnormalized full-support block. -/
theorem twoRestartCanonicalMonicPolynomial_externalNextWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (a : ℝ)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    canonicalMonicPolynomial r (source.uncastSpectrumAt q)
        (twoRestartUnnormalizedNextWeight r
          (source.uncastSpectrumAt q)
          (twoRestartExternalBaseWeight source q a)) = source.Q q := by
  let wQ : TwoRestartUncastWeight r := source.coreFaceWeight
    (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)
  have hdetQFull :
      (finiteMomentGram r (source.uncastSpectrumAt q) wQ).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetQ
  have hQcore : canonicalMonicPolynomial r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) =
        source.Q q := by
    let data := twoRestartScalarFactorAt source q hq
    have horth : ∀ j : Fin r,
        ∑ i, scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i *
          (source.Q q).eval (source.germ.coreRoot q i) *
            source.germ.coreRoot q i ^ (j : ℕ) = 0 := by
      intro j
      have hd := data.phaseWeightQ_orthogonal source.restart_ge_two a j
      have hQfield : data.Q = source.Q q := rfl
      rw [hQfield] at hd
      have hcoreData : data.coreRoot source.restart_ge_two =
          source.germ.coreRoot q := by
        funext i
        exact twoRestartScalarFactorAt_coreRoot source hq i
      have hphaseData : data.phaseWeightQ source.restart_ge_two a =
          scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
        funext i
        exact spectralScalarFactorAt_phaseWeightQ source q a hq i
      rw [hcoreData, hphaseData] at hd
      exact hd
    exact (eq_canonicalMonicPolynomial_of_monic_orthogonal
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four) hdetQ
        (source.Q_monic_on q hq) horth).symm
  have hQfull : canonicalMonicPolynomial r (source.uncastSpectrumAt q) wQ =
      source.Q q := by
    change canonicalMonicPolynomial r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)) = source.Q q
    rw [canonicalMonicPolynomial_appendZeroWeight, hQcore]
  have hraw := twoRestartUnnormalizedNextWeight_externalBaseWeight
    source hq a hdetP
  have hscale : canonicalMonicPolynomial r (source.uncastSpectrumAt q)
      (fun i ↦ source.C0 * wQ i) =
        canonicalMonicPolynomial r (source.uncastSpectrumAt q) wQ := by
    exact canonicalMonicPolynomial_commonScale source.C0_pos.ne'
      hdetQFull (by simpa only [wQ, hraw] using hdetRaw)
  rw [hraw, hscale, hQfull]

/-- The two returned monic polynomial jets are exactly the `KP/KQ` jets
stored by the source tangent construction.  The partner proof explicitly
uses `C0⁻¹ * KQ`, since its moment measure is the unnormalized
`C0 * phaseWeightQ`. -/
theorem twoRestartExternalReturnedPolynomialJets
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (ha : a ∈ source.recoveryDomain) (g : Fin 2)
    (hPa : (source.P q).eval a ≠ 0)
    (hQa : (source.Q q).eval a ≠ 0)
    (hxa : ∀ i, source.germ.coreRoot q i ≠ a)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    ∃ witness : ScalarHopfTangentRateWitness source.restart_ge_two
        (source.P q) (source.Q q) source.C0
        (scalarHopfDelta source.germ.coreRoot q) a
        (source.germ.externalRoot q g)
        (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
          q a g)
        (source.germ.tangent q a g),
      twoRestartGeneralMonicVariation r (source.uncastSpectrumAt q)
          (twoRestartExternalBaseWeight source q a)
          (twoRestartExternalReturnedCoreDirection r
            (source.uncastSpectrumAt q)
            (twoRestartExternalBaseWeight source q a)
            (twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g)) source.C0) =
        witness.pPolynomial ∧
      twoRestartGeneralMonicVariation r (source.uncastSpectrumAt q)
          (twoRestartUnnormalizedNextWeight r
            (source.uncastSpectrumAt q)
            (twoRestartExternalBaseWeight source q a))
          (twoRestartExternalReturnedPartnerDirection r
            (source.uncastSpectrumAt q)
            (twoRestartExternalBaseWeight source q a)
            (twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g)) source.C0) =
        witness.qPolynomial := by
  classical
  let data := twoRestartScalarFactorAt source q hq
  let lam := source.uncastSpectrumAt q
  let wP := twoRestartExternalBaseWeight source q a
  let wQ : TwoRestartUncastWeight r := source.coreFaceWeight
    (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)
  let ie := twoRestartUncastExternalIndex (r := r) g
  let z := twoRestartExternalInsertionDirection wP ie
  let nu := twoRestartUnnormalizedNextWeight r lam wP
  have hdetPFull : (finiteMomentGram r lam wP).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2 (twoRestartPhasePWeight source q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetP
  have hPcanonical : canonicalMonicPolynomial r lam wP = source.P q := by
    exact twoRestartCanonicalMonicPolynomial_externalBaseWeight
      source hq a hdetP
  have hQcanonical : canonicalMonicPolynomial r lam nu = source.Q q := by
    exact twoRestartCanonicalMonicPolynomial_externalNextWeight
      source hq a hdetP hdetQ hdetRaw
  have hraw : nu = fun i ↦ source.C0 * wQ i := by
    exact twoRestartUnnormalizedNextWeight_externalBaseWeight
      source hq a hdetP
  have hconstruction : IsScalarHopfTangentConstruction source.restart_ge_two
      data.P data.Q data.C0 (data.delta source.restart_ge_two) a
      (source.germ.externalRoot q g)
      (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
      (source.germ.tangent q a g) := by
    have hdelta : data.delta source.restart_ge_two =
        scalarHopfDelta source.germ.coreRoot q :=
      spectralScalarFactorAt_delta source q hq
    change IsScalarHopfTangentConstruction source.restart_ge_two
      (source.P q) (source.Q q) source.C0
      (data.delta source.restart_ge_two) a
      (source.germ.externalRoot q g)
      (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
      (source.germ.tangent q a g)
    rw [hdelta]
    exact source.tangentConstruction_on q hq a ha g
  have hproduct : data.P.eval (source.germ.externalRoot q g) *
      data.Q.eval (source.germ.externalRoot q g) = -data.C0 := by
    exact source.external_sheet_on q hq g
  have hcoreData : data.coreRoot source.restart_ge_two =
      source.germ.coreRoot q := by
    funext i
    exact twoRestartScalarFactorAt_coreRoot source hq i
  have hphasePData : data.phaseWeightP source.restart_ge_two a =
      twoRestartPhasePWeight source q a := by
    funext i
    exact (twoRestartPhasePWeight_eq_factorWeight source hq a i).symm
  have hphaseQData : data.phaseWeightQ source.restart_ge_two a =
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a := by
    funext i
    exact spectralScalarFactorAt_phaseWeightQ source q a hq i
  have hwitness := exists_tangentRateWitness_with_reproducingMoments
    source.restart_ge_two data a (source.germ.externalRoot q g)
      (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
      (source.germ.tangent q a g) hconstruction hPa hQa
      (by simpa only [hcoreData] using hxa) hproduct
      (by simpa only [hcoreData, hphasePData] using hdetP)
      (by simpa only [hcoreData, hphaseQData] using hdetQ)
  obtain ⟨witness, hKPdegree, hKQdegree, hKPmoment, hKQmoment⟩ := hwitness
  rw [hcoreData, hphasePData] at hKPmoment
  rw [hcoreData, hphaseQData] at hKQmoment
  have hcoreProduct : ∀ i, wP i ≠ 0 →
      (canonicalMonicPolynomial r lam wP).eval (lam i) *
        (canonicalMonicPolynomial r lam nu).eval (lam i) = source.C0 := by
    intro i hwi
    refine Fin.addCases (motive := fun i ↦ wP i ≠ 0 →
      (canonicalMonicPolynomial r lam wP).eval (lam i) *
        (canonicalMonicPolynomial r lam nu).eval (lam i) = source.C0) ?_ ?_ i hwi
    · intro j _
      rw [hPcanonical, hQcanonical]
      have hd := data.coreRoot_product_eq_C0 source.restart_ge_two j
      rw [hcoreData] at hd
      change (source.P q).eval (source.germ.coreRoot q j) *
          (source.Q q).eval (source.germ.coreRoot q j) = source.C0 at hd
      simpa only [lam, twoRestartUncastSpectrumAt_core] using hd
    · intro j hj
      exfalso
      exact hj (by simp [wP, twoRestartExternalBaseWeight,
        SpectralElevatableHopfConfiguration.coreFaceWeight])
  have hneutral :
      (canonicalMonicPolynomial r lam wP).eval (lam ie) *
        (canonicalMonicPolynomial r lam nu).eval (lam ie) = -source.C0 := by
    rw [hPcanonical, hQcanonical]
    simpa only [lam, ie, twoRestartUncastSpectrumAt_external] using
      source.external_sheet_on q hq g
  have hKPmomentFull : ∀ j : Fin r,
      ∑ i, wP i * witness.KP.eval (lam i) * lam i ^ (j : ℕ) =
        lam ie ^ (j : ℕ) := by
    intro j
    change (∑ i : Fin ((r + 2) + 2),
      source.coreFaceWeight (twoRestartPhasePWeight source q a) i *
        witness.KP.eval
          (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q) i) *
        Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q) i ^
          (j : ℕ)) = _
    rw [Fin.sum_univ_add]
    simp only [SpectralElevatableHopfConfiguration.coreFaceWeight,
      appendZeroWeight_left, appendZeroWeight_right, Fin.append_left,
      Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
    simpa only [lam, ie, twoRestartUncastSpectrumAt_external] using
      hKPmoment j
  let scaledKQ : ℝ[X] := C source.C0⁻¹ * witness.KQ
  have hscaledDegree : scaledKQ.natDegree < r := by
    exact (Polynomial.natDegree_C_mul_le source.C0⁻¹ witness.KQ).trans_lt
      hKQdegree
  have hscaledMoment : ∀ j : Fin r,
      ∑ i, nu i * scaledKQ.eval (lam i) * lam i ^ (j : ℕ) =
        lam ie ^ (j : ℕ) := by
    intro j
    rw [hraw]
    simp only [scaledKQ, eval_mul, eval_C]
    change (∑ i, (source.C0 * wQ i) *
      (source.C0⁻¹ * witness.KQ.eval (lam i)) * lam i ^ (j : ℕ)) = _
    have hsumQ : ∑ i, wQ i * witness.KQ.eval (lam i) *
        lam i ^ (j : ℕ) = lam ie ^ (j : ℕ) := by
      change (∑ i : Fin ((r + 2) + 2),
        source.coreFaceWeight
            (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a) i *
          witness.KQ.eval
            (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q) i) *
          Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q) i ^
            (j : ℕ)) = _
      rw [Fin.sum_univ_add]
      simp only [SpectralElevatableHopfConfiguration.coreFaceWeight,
        appendZeroWeight_left, appendZeroWeight_right, Fin.append_left,
        Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
      simpa only [lam, ie, twoRestartUncastSpectrumAt_external] using
        hKQmoment j
    calc
      _ = (source.C0 * source.C0⁻¹) *
          ∑ i, wQ i * witness.KQ.eval (lam i) * lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = lam ie ^ (j : ℕ) := by
        rw [mul_inv_cancel₀ source.C0_pos.ne', one_mul, hsumQ]
  have hp := twoRestartGeneralMonicVariation_returnedCore_eq_kernel
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four) ie witness.KP
      source.C0_pos.ne' hdetPFull hdetRaw hcoreProduct hneutral
      hKPdegree hKPmomentFull
  have hqJet :=
    twoRestartGeneralMonicVariation_returnedPartner_eq_kernel
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four) ie scaledKQ
      source.C0_pos.ne' hdetPFull hdetRaw hcoreProduct hneutral
      hscaledDegree hscaledMoment
  have hdelta : data.delta source.restart_ge_two =
      scalarHopfDelta source.germ.coreRoot q :=
    spectralScalarFactorAt_delta source q hq
  rw [← hdelta]
  refine ⟨witness, ?_, ?_⟩
  · simpa only [lam, wP, z, ie, hPcanonical,
      twoRestartUncastSpectrumAt_external,
      ScalarHopfTangentRateWitness.pPolynomial] using hp
  · calc
      twoRestartGeneralMonicVariation r lam nu
          (twoRestartExternalReturnedPartnerDirection r lam wP z
            source.C0) =
          C (4 * source.C0 *
            (canonicalMonicPolynomial r lam wP).eval (lam ie)) * scaledKQ :=
        hqJet
      _ = witness.qPolynomial := by
        rw [hPcanonical]
        have hlamie : lam ie = source.germ.externalRoot q g := by
          simp [lam, ie]
        rw [hlamie]
        change C (4 * source.C0 *
            (source.P q).eval (source.germ.externalRoot q g)) *
              (C source.C0⁻¹ * witness.KQ) =
          C (4 * (source.P q).eval (source.germ.externalRoot q g)) *
            witness.KQ
        rw [← mul_assoc, ← C_mul]
        congr 1
        field_simp [source.C0_pos.ne']

/-! ## The normalized returned core curve -/

/-- Restrict the unnormalized two-block return to the core and
divide by its fixed-sheet value `C0^2`. -/
def twoRestartExternalUnnormalizedReturnedCoreCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) (t : ℝ) : Fin (r + 2) → ℝ :=
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  fun i ↦ twoRestartUnnormalizedReturnShape r lam
    (fun j ↦ w j + t * z j) (Fin.castAdd 2 i) / source.C0 ^ 2

/-- Normalize the returned core back to total mass one. -/
def twoRestartExternalNormalizedReturnedCoreCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) (t : ℝ) : Fin (r + 2) → ℝ :=
  let W := twoRestartExternalUnnormalizedReturnedCoreCurve
    source q a g t
  fun i ↦ W i / ∑ j, W j

/-- Generic finite-mass normalization removes the derivative of the total
mass, hence exactly one radial component. -/
theorem HasDerivAt.twoRestart_normalizeFiniteWeight
    {J : Type*} [Fintype J]
    {W : ℝ → J → ℝ} {w y : J → ℝ}
    (hW : HasDerivAt W y 0) (hWzero : W 0 = w)
    (hwsum : ∑ i, w i = 1) :
    HasDerivAt
      (fun t i ↦ W t i / ∑ j, W t j)
      (fun i ↦ y i - w i * ∑ j, y j) 0 := by
  have hcoord (i : J) : HasDerivAt (fun t ↦ W t i) (y i) 0 := by
    have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt i
    simpa using hi.hasDerivAt
  have hsum : HasDerivAt (fun t ↦ ∑ j, W t j) (∑ j, y j) 0 := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset J))
      (fun j _ ↦ hcoord j)
    convert h using 1 <;> try rfl
    funext t
    simp
  have hsumzero : (∑ j, W 0 j) = 1 := by rw [hWzero, hwsum]
  apply hasDerivAt_pi.2
  intro i
  have hquot := (hcoord i).div hsum (by simp [hsumzero])
  convert hquot using 1 <;> try rfl
  rw [hWzero, hwsum]
  ring

/-- Before core-mass normalization, the external insertion has returned
Uvarov direction minus the one radial incoming direction. -/
theorem hasDerivAt_twoRestartExternalUnnormalizedReturnedCoreCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    let lam := source.uncastSpectrumAt q
    let w := twoRestartExternalBaseWeight source q a
    let z := twoRestartExternalInsertionDirection w
      (twoRestartUncastExternalIndex g)
    let returned := twoRestartExternalReturnedCoreDirection
      r lam w z source.C0
    HasDerivAt
      (twoRestartExternalUnnormalizedReturnedCoreCurve source q a g)
      (fun i ↦ returned (Fin.castAdd 2 i) - w (Fin.castAdd 2 i)) 0 := by
  classical
  dsimp only
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  let raw := twoRestartUnnormalizedNextWeight r lam w
  let zraw := twoRestartUnnormalizedNextWeightVariation r lam w z
  let P := canonicalMonicPolynomial r lam w
  let p := twoRestartGeneralMonicVariation r lam w z
  let Q := canonicalMonicPolynomial r lam raw
  let qJet := twoRestartGeneralMonicVariation r lam raw zraw
  let dshape : TwoRestartUncastWeight r := fun i ↦
    z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
      2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
        (p.eval (lam i) * Q.eval (lam i) +
          P.eval (lam i) * qJet.eval (lam i))
  have hdetPFull : (finiteMomentGram r lam w).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2 (twoRestartPhasePWeight source q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetP
  have hPcanonical : P = source.P q :=
    twoRestartCanonicalMonicPolynomial_externalBaseWeight
      source hq a hdetP
  have hQcanonical : Q = source.Q q :=
    twoRestartCanonicalMonicPolynomial_externalNextWeight
      source hq a hdetP hdetQ hdetRaw
  have hprod (i : Fin (r + 2)) :
      P.eval (lam (Fin.castAdd 2 i)) * Q.eval (lam (Fin.castAdd 2 i)) =
        source.C0 := by
    rw [hPcanonical, hQcanonical]
    have hd := (twoRestartScalarFactorAt source q hq).coreRoot_product_eq_C0
      source.restart_ge_two i
    rw [twoRestartScalarFactorAt_coreRoot source hq i] at hd
    change (source.P q).eval (source.germ.coreRoot q i) *
      (source.Q q).eval (source.germ.coreRoot q i) = source.C0 at hd
    simpa only [lam, twoRestartUncastSpectrumAt_core] using hd
  have hz (i : Fin (r + 2)) :
      z (Fin.castAdd 2 i) = -w (Fin.castAdd 2 i) := by
    have hne : Fin.castAdd 2 i ≠ Fin.natAdd (r + 2) g := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [z, twoRestartExternalInsertionDirection,
      twoRestartUncastExternalIndex, hne]
  have hshape : HasDerivAt
      (fun s ↦ twoRestartUnnormalizedReturnShape r lam
        (fun i ↦ w i + s * z i)) dshape 0 := by
    simpa only [P, p, raw, zraw, Q, qJet, dshape] using
      (hasDerivAt_twoRestartUnnormalizedReturnShape_affineLine
        (lam := lam) (w := w) (z := z) hdetPFull hdetRaw)
  apply hasDerivAt_pi.2
  intro i
  have hi := hasFDerivAt_pi'.1 hshape.hasFDerivAt (Fin.castAdd 2 i)
  have hi' : HasDerivAt
      (fun s ↦ twoRestartUnnormalizedReturnShape r lam
        (fun j ↦ w j + s * z j) (Fin.castAdd 2 i))
      (dshape (Fin.castAdd 2 i)) 0 := by
    simpa using hi.hasDerivAt
  have hiDiv := hi'.div_const (source.C0 ^ 2)
  have hiDiv' : HasDerivAt
      (fun s ↦ twoRestartExternalUnnormalizedReturnedCoreCurve
        source q a g s i)
      (dshape (Fin.castAdd 2 i) / source.C0 ^ 2) 0 := by
    simpa [twoRestartExternalUnnormalizedReturnedCoreCurve,
      lam, w, z] using hiDiv
  apply hiDiv'.congr_deriv
  change dshape (Fin.castAdd 2 i) / source.C0 ^ 2 =
    twoRestartExternalReturnedCoreDirection r lam w z source.C0
        (Fin.castAdd 2 i) - w (Fin.castAdd 2 i)
  dsimp only [dshape, twoRestartExternalReturnedCoreDirection,
    P, p, Q, qJet, raw, zraw]
  rw [hz i, hprod i]
  field_simp [source.C0_pos.ne']
  ring

/-- The unnormalized returned core is based at the displayed `P` phase. -/
theorem twoRestartExternalUnnormalizedReturnedCoreCurve_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    twoRestartExternalUnnormalizedReturnedCoreCurve source q a g 0 =
      twoRestartPhasePWeight source q a := by
  classical
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let raw := twoRestartUnnormalizedNextWeight r lam w
  let P := canonicalMonicPolynomial r lam w
  let Q := canonicalMonicPolynomial r lam raw
  have hPcanonical : P = source.P q :=
    twoRestartCanonicalMonicPolynomial_externalBaseWeight
      source hq a hdetP
  have hQcanonical : Q = source.Q q :=
    twoRestartCanonicalMonicPolynomial_externalNextWeight
      source hq a hdetP hdetQ hdetRaw
  funext i
  have hprod : P.eval (lam (Fin.castAdd 2 i)) *
      Q.eval (lam (Fin.castAdd 2 i)) = source.C0 := by
    rw [hPcanonical, hQcanonical]
    have hd := (twoRestartScalarFactorAt source q hq).coreRoot_product_eq_C0
      source.restart_ge_two i
    rw [twoRestartScalarFactorAt_coreRoot source hq i] at hd
    change (source.P q).eval (source.germ.coreRoot q i) *
      (source.Q q).eval (source.germ.coreRoot q i) = source.C0 at hd
    simpa only [lam, twoRestartUncastSpectrumAt_core] using hd
  simp only [twoRestartExternalUnnormalizedReturnedCoreCurve,
    twoRestartUnnormalizedReturnShape, zero_mul, add_zero]
  change w (Fin.castAdd 2 i) *
      (P.eval (lam (Fin.castAdd 2 i)) * Q.eval (lam (Fin.castAdd 2 i))) ^ 2 /
        source.C0 ^ 2 = twoRestartPhasePWeight source q a i
  rw [hprod]
  change twoRestartExternalBaseWeight source q a (Fin.castAdd 2 i) *
      source.C0 ^ 2 / source.C0 ^ 2 =
    twoRestartPhasePWeight source q a i
  rw [twoRestartExternalBaseWeight_core]
  field_simp [source.C0_pos.ne']

/-- Core-mass normalization removes the residual radial term. -/
theorem hasDerivAt_twoRestartExternalNormalizedReturnedCoreCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    let lam := source.uncastSpectrumAt q
    let w := twoRestartExternalBaseWeight source q a
    let z := twoRestartExternalInsertionDirection w
      (twoRestartUncastExternalIndex g)
    let returned := twoRestartExternalReturnedCoreDirection
      r lam w z source.C0
    HasDerivAt
      (twoRestartExternalNormalizedReturnedCoreCurve source q a g)
      (fun i ↦ returned (Fin.castAdd 2 i) -
        (∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)) *
          w (Fin.castAdd 2 i)) 0 := by
  classical
  dsimp only
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  let returned := twoRestartExternalReturnedCoreDirection
    r lam w z source.C0
  let wcore : Fin (r + 2) → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let y : Fin (r + 2) → ℝ := fun i ↦ returned (Fin.castAdd 2 i) - wcore i
  have hW : HasDerivAt
      (twoRestartExternalUnnormalizedReturnedCoreCurve source q a g)
      y 0 := by
    simpa only [lam, w, z, returned, wcore, y] using
      hasDerivAt_twoRestartExternalUnnormalizedReturnedCoreCurve
        source hq g hdetP hdetQ hdetRaw
  have hWzero :
      twoRestartExternalUnnormalizedReturnedCoreCurve source q a g 0 =
        wcore := by
    simpa only [w, wcore, twoRestartExternalBaseWeight_core] using
      twoRestartExternalUnnormalizedReturnedCoreCurve_zero
        source hq g hdetP hdetQ hdetRaw
  have hwsum : ∑ i : Fin (r + 2), wcore i = 1 := by
    dsimp only [wcore, w]
    simpa only [twoRestartExternalBaseWeight_core] using
      twoRestartPhasePWeight_sum source hq a
  have hnormalized :=
    HasDerivAt.twoRestart_normalizeFiniteWeight hW hWzero hwsum
  change HasDerivAt
    (twoRestartExternalNormalizedReturnedCoreCurve source q a g)
    (fun i ↦ returned (Fin.castAdd 2 i) -
      (∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)) *
        w (Fin.castAdd 2 i)) 0
  unfold twoRestartExternalNormalizedReturnedCoreCurve
  apply hnormalized.congr_deriv
  funext i
  dsimp only [y, wcore]
  have hsumSub :
      (∑ j : Fin (r + 2),
        (returned (Fin.castAdd 2 j) - w (Fin.castAdd 2 j))) =
      (∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)) - 1 := by
    rw [Finset.sum_sub_distrib]
    simpa only [wcore] using congrArg
      (fun c : ℝ ↦ (∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)) - c)
      hwsum
  rw [hsumSub]
  ring

/-! ## Radial invariance and restriction to the core face -/

theorem twoRestartGeneralMonicCoefficients_appendZeroWeight
    {n m r : ℕ} (lam : Fin n → ℝ) (external : Fin m → ℝ)
    (w : Fin n → ℝ) :
    generalMonicCoefficients r (Fin.append lam external)
        (appendZeroWeight m w) =
      generalMonicCoefficients r lam w := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_appendZeroWeight,
    generalMonicMomentTail_appendZeroWeight]

/-- The lower-polynomial jet commutes with insertion of zero-weight
external nodes. -/
theorem twoRestartGeneralMonicVariation_appendZeroWeight
    {n m r : ℕ} (lam : Fin n → ℝ) (external : Fin m → ℝ)
    {w z : Fin n → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    twoRestartGeneralMonicVariation r lam w z =
      twoRestartGeneralMonicVariation r (Fin.append lam external)
        (appendZeroWeight m w) (appendZeroWeight m z) := by
  let coreCoeff : (Fin n → ℝ) → (Fin r → ℝ) :=
    fun v ↦ generalMonicCoefficients r lam v
  let fullCoeff : (Fin (n + m) → ℝ) → (Fin r → ℝ) :=
    fun v ↦ generalMonicCoefficients r (Fin.append lam external) v
  let line : ℝ → Fin n → ℝ := fun s ↦ w + s • z
  have hline : HasDerivAt line z 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const z).const_add w
  have hembedLine : HasDerivAt
      (fun s ↦ appendZeroWeight m (line s))
      (appendZeroWeight m z) 0 := by
    rw [show (fun s ↦ appendZeroWeight m (line s)) =
        fun s ↦ appendZeroWeight m w + s • appendZeroWeight m z by
      funext s i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [appendZeroWeight, line]
      · intro j
        simp [appendZeroWeight, line]]
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const
      (appendZeroWeight m z)).const_add (appendZeroWeight m w)
  have hdetFull : (finiteMomentGram r (Fin.append lam external)
      (appendZeroWeight m w)).det ≠ 0 := by
    rwa [finiteMomentGram_appendZeroWeight]
  have hcore : HasDerivAt (fun s ↦ coreCoeff (line s))
      ((fderiv ℝ coreCoeff w) z) 0 := by
    exact (analyticAt_generalMonicCoefficients r lam hdet).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline (by simp [line])
  have hfull : HasDerivAt
      (fun s ↦ fullCoeff (appendZeroWeight m (line s)))
      ((fderiv ℝ fullCoeff (appendZeroWeight m w))
        (appendZeroWeight m z)) 0 := by
    exact (analyticAt_generalMonicCoefficients r (Fin.append lam external)
      hdetFull).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hembedLine (by simp [line])
  have hfun :
      (fun s ↦ fullCoeff (appendZeroWeight m (line s))) =
        fun s ↦ coreCoeff (line s) := by
    funext s
    exact twoRestartGeneralMonicCoefficients_appendZeroWeight
      lam external (line s)
  rw [hfun] at hfull
  have hderiv := hfull.unique hcore
  unfold twoRestartGeneralMonicVariation
  rw [hderiv]

/-- Canonical monic coefficients have zero derivative in the common radial
direction, in every degree and on every finite support. -/
theorem fderiv_twoRestartGeneralMonicCoefficients_radial_eq_zero
    {r : ℕ} {lam w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    (fderiv ℝ (fun v : ι → ℝ ↦ generalMonicCoefficients r lam v) w) w = 0 := by
  let c : Fin r → ℝ :=
    (fderiv ℝ (fun v : ι → ℝ ↦ generalMonicCoefficients r lam v) w) w
  have hmoment (j : Fin r) :
      ∑ i, w i *
          (twoRestartGeneralMonicVariation r lam w w).eval (lam i) *
          lam i ^ (j : ℕ) = 0 := by
    have hv := twoRestartGeneralMonicVariation_orthogonality
      (lam := lam) (w := w) (z := w) hdet j
    have horth := generalMonicCoefficients_orthogonal r lam w hdet j
    have horth' :
        ∑ i, w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
            lam i ^ (j : ℕ) = 0 := by
      simpa only [canonicalMonicPolynomial_eval] using horth
    rw [horth'] at hv
    simpa using hv
  have hmul : (finiteMomentGram r lam w).mulVec c = 0 := by
    funext j
    rw [finiteMomentGram_mulVec]
    change (∑ i, w i * lowerPolynomialEval c (lam i) *
      lam i ^ (j : ℕ)) = 0
    simpa only [c, ← twoRestartGeneralMonicVariation_eval] using
      hmoment j
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul

theorem twoRestartGeneralMonicVariation_sub_smul_radial
    {r : ℕ} {lam w z : ι → ℝ} (c : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    twoRestartGeneralMonicVariation r lam w (z - c • w) =
      twoRestartGeneralMonicVariation r lam w z := by
  let L := fderiv ℝ
    (fun v : ι → ℝ ↦ generalMonicCoefficients r lam v) w
  have hradial : L w = 0 :=
    fderiv_twoRestartGeneralMonicCoefficients_radial_eq_zero hdet
  have hcoeff : L (z - c • w) = L z := by
    rw [map_sub, map_smul, hradial]
    simp
  unfold twoRestartGeneralMonicVariation
  rw [hcoeff]

/-- The coefficient-state curve obtained by decoding the normalized returned
core weight. -/
def twoRestartExternalReturnedCoreCoefficientCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) (t : ℝ) :
    TwoRestartPhaseCoefficientState r :=
  twoRestartPhaseWeightToCoefficientChart source q
    (twoRestartExternalNormalizedReturnedCoreCurve source q a g t)

/-- The lower-polynomial jet of the normalized core curve is unchanged by
the core-mass radial correction and hence is the full returned Uvarov jet. -/
theorem twoRestartNormalizedReturnedCoreVariation_eq_full
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0) :
    let lam := source.uncastSpectrumAt q
    let w := twoRestartExternalBaseWeight source q a
    let z := twoRestartExternalInsertionDirection w
      (twoRestartUncastExternalIndex g)
    let returned := twoRestartExternalReturnedCoreDirection
      r lam w z source.C0
    let c := ∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)
    let wcore : Fin (r + 2) → ℝ := fun i ↦ w (Fin.castAdd 2 i)
    let ycore : Fin (r + 2) → ℝ := fun i ↦
      returned (Fin.castAdd 2 i) - c * wcore i
    twoRestartGeneralMonicVariation r (source.germ.coreRoot q)
        wcore ycore =
      twoRestartGeneralMonicVariation r lam w returned := by
  classical
  dsimp only
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  let returned := twoRestartExternalReturnedCoreDirection
    r lam w z source.C0
  let c := ∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)
  let wcore : Fin (r + 2) → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin (r + 2) → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - c * wcore i
  have hwEmbed : appendZeroWeight 2 wcore = w := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [appendZeroWeight, wcore]
    · intro j
      simp [w, twoRestartExternalBaseWeight,
        SpectralElevatableHopfConfiguration.coreFaceWeight]
  have hyEmbed : appendZeroWeight 2 ycore = returned - c • w := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [appendZeroWeight, ycore, wcore]
    · intro j
      simp [ycore, returned, twoRestartExternalReturnedCoreDirection,
        w, twoRestartExternalBaseWeight,
        SpectralElevatableHopfConfiguration.coreFaceWeight]
  have hdetFull : (finiteMomentGram r lam w).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2 (twoRestartPhasePWeight source q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetP
  have hdetCore : (finiteMomentGram r (source.germ.coreRoot q) wcore).det ≠ 0 := by
    simpa [wcore, w] using hdetP
  calc
    twoRestartGeneralMonicVariation r (source.germ.coreRoot q)
        wcore ycore =
      twoRestartGeneralMonicVariation r lam
        (appendZeroWeight 2 wcore) (appendZeroWeight 2 ycore) :=
      twoRestartGeneralMonicVariation_appendZeroWeight
        (source.germ.coreRoot q) (source.germ.externalRoot q) hdetCore
    _ = twoRestartGeneralMonicVariation r lam w
        (returned - c • w) := by rw [hwEmbed, hyEmbed]
    _ = twoRestartGeneralMonicVariation r lam w returned :=
      twoRestartGeneralMonicVariation_sub_smul_radial c hdetFull

/-- At time zero, the normalized returned core is the displayed `P` phase. -/
theorem twoRestartExternalNormalizedReturnedCoreCurve_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    twoRestartExternalNormalizedReturnedCoreCurve source q a g 0 =
      twoRestartPhasePWeight source q a := by
  have hzero := twoRestartExternalUnnormalizedReturnedCoreCurve_zero
    source hq g hdetP hdetQ hdetRaw
  have hsum := twoRestartPhasePWeight_sum source hq a
  funext i
  simp only [twoRestartExternalNormalizedReturnedCoreCurve]
  rw [hzero, hsum, div_one]

/-- Decoding the normalized returned core gives a coefficient tangent whose
incoming monic polynomial is the returned Uvarov polynomial jet. -/
theorem hasDerivAt_twoRestartExternalReturnedCoreCoefficientCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    let lam := source.uncastSpectrumAt q
    let w := twoRestartExternalBaseWeight source q a
    let z := twoRestartExternalInsertionDirection w
      (twoRestartUncastExternalIndex g)
    let returned := twoRestartExternalReturnedCoreDirection
      r lam w z source.C0
    ∃ v : TwoRestartPhaseCoefficientState r,
      HasDerivAt
          (twoRestartExternalReturnedCoreCoefficientCurve source q a g)
          v 0 ∧
        twoRestartLowerVariationPolynomial v.2 =
          twoRestartGeneralMonicVariation r lam w returned := by
  classical
  dsimp only
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  let returned := twoRestartExternalReturnedCoreDirection
    r lam w z source.C0
  let c := ∑ j : Fin (r + 2), returned (Fin.castAdd 2 j)
  let wcore : Fin (r + 2) → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin (r + 2) → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - c * wcore i
  let W := twoRestartExternalNormalizedReturnedCoreCurve source q a g
  let decoder := twoRestartPhaseWeightToCoefficientChart source q
  let curve := twoRestartExternalReturnedCoreCoefficientCurve source q a g
  let v := (fderiv ℝ decoder wcore) ycore
  have hwcore : wcore = twoRestartPhasePWeight source q a := by
    funext i
    simp [wcore, w]
  have hW : HasDerivAt W ycore 0 := by
    simpa only [lam, w, z, returned, c, wcore, ycore, W] using
      hasDerivAt_twoRestartExternalNormalizedReturnedCoreCurve
        source hq g hdetP hdetQ hdetRaw
  have hWzero : W 0 = wcore := by
    simpa only [W, hwcore] using
      twoRestartExternalNormalizedReturnedCoreCurve_zero
        source hq g hdetP hdetQ hdetRaw
  have hPeval (i : Fin (r + 2)) :
      (source.P q).eval (source.germ.coreRoot q i) ≠ 0 :=
    source.core_P_eval_ne_zero hq i
  have hweight : twoRestartPhaseCoefficientWeight source q a
      (source.P q) = wcore := by
    rw [hwcore]
    exact (twoRestartPhaseCoefficientWeight_P_eq_phaseP
      source hq a).2
  have hdetCoefficient :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientWeight source q a
          (source.P q))).det ≠ 0 := by
    rw [hweight]
    simpa only [hwcore] using hdetP
  have hcanonical : canonicalMonicPolynomial r (source.germ.coreRoot q)
      wcore = source.P q := by
    rw [← hweight]
    exact (twoRestartPhaseCoefficientPolynomial_eq_canonical hq
      (source.P_monic_on q hq) hPeval hdetCoefficient).symm
  have hdetCore :
      (finiteMomentGram r (source.germ.coreRoot q) wcore).det ≠ 0 := by
    simpa only [hwcore] using hdetP
  have hscale : twoRestartRecoveredCoefficientScale source q wcore
      (canonicalMonicPolynomial r (source.germ.coreRoot q) wcore) ≠ 0 := by
    rw [hcanonical, ← hweight,
      twoRestartRecoveredCoefficientScale_coefficientWeight hq hPeval,
      (twoRestartPhaseCoefficientWeight_P_eq_phaseP source hq a).1]
    exact source.C0_pos.ne'
  have hdecoder : AnalyticAt ℝ decoder wcore := by
    simpa only [decoder] using
      twoRestartPhaseWeightToCoefficientChart_analyticAt hdetCore hscale
  have hcurve : HasDerivAt curve v 0 := by
    have ht := hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hW hWzero.symm
    change HasDerivAt (decoder ∘ W) v 0
    simpa only [v] using ht
  refine ⟨v, ?_, ?_⟩
  · simpa only [curve] using hcurve
  have hsecond : HasDerivAt (fun s ↦ (curve s).2) v.2 0 := by
    have ht := (hasFDerivAt_snd (p := curve 0)).comp_hasDerivAt 0 hcurve
    change HasDerivAt (fun s ↦ (curve s).2) v.2 0 at ht
    exact ht
  let coeff : (Fin (r + 2) → ℝ) → (Fin r → ℝ) :=
    fun x ↦ generalMonicCoefficients r (source.germ.coreRoot q) x
  have hcoeff : HasDerivAt (fun s ↦ coeff (W s))
      ((fderiv ℝ coeff wcore) ycore) 0 := by
    exact (analyticAt_generalMonicCoefficients r
      (source.germ.coreRoot q) hdetCore).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hW hWzero.symm
  have hsecondFun : (fun s ↦ (curve s).2) = fun s ↦ coeff (W s) := by
    rfl
  rw [hsecondFun] at hsecond
  have hvSecond : v.2 = (fderiv ℝ coeff wcore) ycore :=
    hsecond.unique hcoeff
  calc
    twoRestartLowerVariationPolynomial v.2 =
        twoRestartGeneralMonicVariation r
          (source.germ.coreRoot q) wcore ycore := by
      unfold twoRestartGeneralMonicVariation
      rw [hvSecond]
    _ = twoRestartGeneralMonicVariation r lam w returned := by
      simpa only [lam, w, z, returned, c, wcore, ycore] using
        twoRestartNormalizedReturnedCoreVariation_eq_full
        source g hdetP

/-- The decoded incoming polynomial tangent is exactly the source tangent
witness's `pPolynomial`. -/
theorem exists_twoRestartExternalReturnedCoreCoefficientCurve_pJet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (ha : a ∈ source.recoveryDomain) (g : Fin 2)
    (hPa : (source.P q).eval a ≠ 0)
    (hQa : (source.Q q).eval a ≠ 0)
    (hxa : ∀ i, source.germ.coreRoot q i ≠ a)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    ∃ witness : ScalarHopfTangentRateWitness source.restart_ge_two
          (source.P q) (source.Q q) source.C0
          (scalarHopfDelta source.germ.coreRoot q) a
          (source.germ.externalRoot q g)
          (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
            q a g)
          (source.germ.tangent q a g),
      ∃ v : TwoRestartPhaseCoefficientState r,
        HasDerivAt
            (twoRestartExternalReturnedCoreCoefficientCurve
              source q a g) v 0 ∧
          twoRestartLowerVariationPolynomial v.2 =
            witness.pPolynomial := by
  obtain ⟨witness, hp, _hqJet⟩ :=
    twoRestartExternalReturnedPolynomialJets source hq ha g hPa hQa
      hxa hdetP hdetQ hdetRaw
  obtain ⟨v, hv, hvp⟩ :=
    hasDerivAt_twoRestartExternalReturnedCoreCoefficientCurve
      source hq g hdetP hdetQ hdetRaw
  exact ⟨witness, v, hv, hvp.trans hp⟩

/-! ## Identification in the intrinsic factor chart -/

set_option maxHeartbeats 12000000 in
/-- The inverse factor-chart tangent associated with a source tangent witness
has the witness's incoming polynomial jet.  This uses only the exact factor
identity and coprime uniqueness. -/
theorem twoRestartPhaseCoordinateLinearEquiv_symm_pJet_eq_witness
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    {x normal : ℝ} {B : Fin (r - 1) → ℝ}
    (witness : ScalarHopfTangentRateWitness source.restart_ge_two
      (source.P q) (source.Q q) source.C0
      (scalarHopfDelta source.germ.coreRoot q) a x normal B)
    (hpdeg : witness.pPolynomial.natDegree < r)
    (hqdeg : witness.qPolynomial.natDegree < r) :
    let target := twoRestartFullCoreFactorDirection
      source.restart_ge_two normal B
    let v := (twoRestartPhaseCoordinateLinearEquiv
      source hq a hcoprime hdetQ).symm target
    twoRestartLowerVariationPolynomial v.2 = witness.pPolynomial := by
  classical
  dsimp only
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let target := twoRestartFullCoreFactorDirection
    source.restart_ge_two normal B
  let L := twoRestartPhaseCoordinateLinearEquiv
    source hq a hcoprime hdetQ
  let v : TwoRestartPhaseCoefficientState r := L.symm target
  let bcoeff := twoRestartPhasePartnerLowerCoefficients source q
  let db : Fin r → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := twoRestartLowerVariationPolynomial v.2
  let qJet := twoRestartLowerVariationPolynomial db
  have hv : (fderiv ℝ phi c₀) v = target := by
    change (L : TwoRestartPhaseCoefficientState r →L[ℝ]
      TwoRestartPhaseFactorState r) (L.symm target) = target
    exact L.apply_symm_apply target
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff, c₀] using
      twoRestartPhasePartnerLowerCoefficients_analyticAt_base
        source hq a hdetQ
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    have ht := hbAnalytic.differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hline₀.symm
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using ht
  have hA₀ : generalMonicPolynomial r (line 0).2 = source.P q := by
    rw [hline₀]
    exact twoRestartPhaseCoefficientBase_incoming source hq a
  have hB₀ : generalMonicPolynomial r (bcoeff (line 0)) = source.Q q := by
    rw [hline₀]
    rw [← twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial]
    change twoRestartPhasePartnerPolynomial source q a
      (twoRestartPhaseIncomingPolynomial c₀) = source.Q q
    rw [twoRestartPhaseCoefficientBase_incoming source hq a]
    exact twoRestartPhasePartnerPolynomial_P_eq_Q source hq a hdetQ
  have hwProduct : witness.pPolynomial * source.Q q +
      source.P q * witness.qPolynomial =
        C (B (scalarHopfCIndex source.restart_ge_two)) +
          C normal * witness.L +
          scalarHopfDelta source.germ.coreRoot q *
            scalarHopfHVariation source.restart_ge_two B := by
    have h := witness.factor_identity
    dsimp only [ScalarHopfTangentRateWitness.pPolynomial,
      ScalarHopfTangentRateWitness.qPolynomial] at h ⊢
    linear_combination h
  have hpoly : pJet * source.Q q + source.P q * qJet =
      witness.pPolynomial * source.Q q +
        source.P q * witness.qPolynomial := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton a)).mono
    intro t ht
    simp only [Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq]
    have hnamed := hasDerivAt_twoRestartPhaseProduct_of_phaseJet
      source hq hdetQ t ht (v := v) (u := normal) (B := B) hv
    have hAi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
      hcoeffLine (t := t)
    have hBi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
      hbLine (t := t)
    have hdirect := hAi.mul hBi
    rw [hA₀, hB₀] at hdirect
    have hslope : pJet.eval t * (source.Q q).eval t +
        (source.P q).eval t * qJet.eval t =
      (scalarHopfDelta source.germ.coreRoot q).eval t *
          (scalarHopfHVariation source.restart_ge_two B).eval t +
        B (scalarHopfCIndex source.restart_ge_two) +
        normal * ((scalarHopfDelta source.germ.coreRoot q).eval t -
          (scalarHopfDelta source.germ.coreRoot q).eval a) / (t - a) := by
      exact hdirect.unique hnamed
    have hL := congrArg (fun p : ℝ[X] ↦ p.eval t) witness.L_identity
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hL
    have hLeval : witness.L.eval t =
        ((scalarHopfDelta source.germ.coreRoot q).eval t -
          (scalarHopfDelta source.germ.coreRoot q).eval a) / (t - a) := by
      apply (eq_div_iff (sub_ne_zero.mpr ht)).2
      simpa [mul_comm] using hL
    have hwEval := congrArg (fun p : ℝ[X] ↦ p.eval t) hwProduct
    simp only [eval_add, eval_mul, eval_C] at hwEval
    simp only [eval_add, eval_mul]
    rw [hslope, hwEval, hLeval]
    ring
  let dp := pJet - witness.pPolynomial
  let dq := qJet - witness.qPolynomial
  have hdpdeg : dp.natDegree < r := by
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (twoRestartLowerVariationPolynomial_natDegree_lt
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) v.2) hpdeg)
  have hdqdeg : dq.natDegree < r := by
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (twoRestartLowerVariationPolynomial_natDegree_lt
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) db) hqdeg)
  have hdpMem : dp ∈ Polynomial.degreeLT ℝ r := by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : dp = 0
    · rw [hz, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).1 hdpdeg
  have hdqMem : dq ∈ Polynomial.degreeLT ℝ r := by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : dq = 0
    · rw [hz, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).1 hdqdeg
  let pq : Polynomial.degreeLT ℝ r × Polynomial.degreeLT ℝ r :=
    (⟨dp, hdpMem⟩, ⟨dq, hdqMem⟩)
  have hpqMap : scalarPhaseSplittingLinearMap
      (source.P q) (source.Q q) (source.P_monic_on q hq)
        (source.Q_monic_on q hq) pq = 0 := by
    apply Subtype.ext
    change source.Q q * dp + source.P q * dq = 0
    dsimp only [dp, dq]
    rw [mul_sub, mul_sub, ← add_sub_add_comm]
    rw [mul_comm (source.Q q) pJet,
      mul_comm (source.Q q) witness.pPolynomial]
    exact sub_eq_zero.mpr hpoly
  have hpqZero : pq = 0 := by
    apply scalarPhaseSplittingLinearMap_injective
      (source.P_monic_on q hq) (source.Q_monic_on q hq) hcoprime
    rw [hpqMap, map_zero]
  have hdpZero : dp = 0 := by
    have h := congrArg
      (fun z : Polynomial.degreeLT ℝ r × Polynomial.degreeLT ℝ r ↦
        ((z.1 : Polynomial.degreeLT ℝ r) : ℝ[X])) hpqZero
    change dp = 0 at h
    exact h
  exact sub_eq_zero.mp hdpZero

set_option maxHeartbeats 12000000 in
/-- The complete non-root phase-coordinate column of the external
insertion is the source's named normal/tangent vector. The recovered-root
component is intentionally left existential: it belongs to the recovery
remainder and the physical core column only uses this non-root projection. -/
theorem twoRestartExternalReturnedPhaseCoordinateJet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (ha : a ∈ source.recoveryDomain)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (g : Fin 2)
    (hPa : (source.P q).eval a ≠ 0)
    (hQa : (source.Q q).eval a ≠ 0)
    (hxa : ∀ i, source.germ.coreRoot q i ≠ a)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    ∃ v : TwoRestartPhaseCoefficientState r,
      HasDerivAt
          (twoRestartExternalReturnedCoreCoefficientCurve source q a g)
          v 0 ∧
        ((fderiv ℝ (twoRestartPhaseCoordinateMap source q)
          (twoRestartPhaseCoefficientBase source q a)) v).2 =
          (twoRestartFullCoreFactorDirection source.restart_ge_two
            (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
              q a g)
            (source.germ.tangent q a g)).2 := by
  classical
  obtain ⟨witness, hpFull, hqFull⟩ :=
    twoRestartExternalReturnedPolynomialJets source hq ha g hPa hQa
      hxa hdetP hdetQ hdetRaw
  obtain ⟨v, hcurve, hvpFull⟩ :=
    hasDerivAt_twoRestartExternalReturnedCoreCoefficientCurve
      source hq g hdetP hdetQ hdetRaw
  let normal := scalarHopfNormalCoeff source.P source.Q
    source.germ.externalRoot q a g
  let B := source.germ.tangent q a g
  let target := twoRestartFullCoreFactorDirection
    source.restart_ge_two normal B
  let L := twoRestartPhaseCoordinateLinearEquiv
    source hq a hcoprime hdetQ
  let vt : TwoRestartPhaseCoefficientState r := L.symm target
  have hpdeg : witness.pPolynomial.natDegree < r := by
    rw [← hpFull]
    exact twoRestartGeneralMonicVariation_natDegree_lt
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four) _ _ _
  have hqdeg : witness.qPolynomial.natDegree < r := by
    rw [← hqFull]
    exact twoRestartGeneralMonicVariation_natDegree_lt
      (lt_of_lt_of_le (by norm_num) source.restart_ge_four) _ _ _
  have hvtp : twoRestartLowerVariationPolynomial vt.2 =
      witness.pPolynomial := by
    simpa only [normal, B, target, L, vt] using
      twoRestartPhaseCoordinateLinearEquiv_symm_pJet_eq_witness
        source hq hcoprime hdetQ witness hpdeg hqdeg
  have hvp : twoRestartLowerVariationPolynomial v.2 =
      witness.pPolynomial := hvpFull.trans hpFull
  have hvsecond : v.2 = vt.2 := by
    funext j
    have h := congrArg (fun p : ℝ[X] ↦ p.coeff (j : ℕ))
      (hvp.trans hvtp.symm)
    simpa only [twoRestartLowerVariationPolynomial_coeff_fin] using h
  have hdetQEventually : ∀ᶠ a' in nhds a,
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a')).det ≠ 0 := by
    have hw : ContinuousAt
        (fun a' : ℝ ↦ scalarHopfPhaseWeightQ source.P
          source.germ.coreRoot q a') a := by
      apply continuousAt_pi.mpr
      intro i
      unfold scalarHopfPhaseWeightQ
      fun_prop
    have hc : ContinuousAt
        (fun a' : ℝ ↦ (finiteMomentGram r (source.germ.coreRoot q)
          (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a')).det) a := by
      exact (contDiff_finiteMomentGram_det r
        (source.germ.coreRoot q)).continuous.continuousAt.comp hw
    exact hc.eventually_ne hdetQ
  let k := v.1 - vt.1
  have hvSplit : v = vt + (k, (0 : Fin r → ℝ)) := by
    apply Prod.ext
    · simp [k]
    · simpa using hvsecond
  have hroot :
      (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
        (twoRestartPhaseCoefficientBase source q a))
          (k, (0 : Fin r → ℝ)) = (k, (0 : Fin r → ℝ)) :=
    twoRestartPhaseCoordinateMap_fderiv_rootOnly_base
      source hq hdetQEventually
  have hvt :
      (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
        (twoRestartPhaseCoefficientBase source q a)) vt = target := by
    change (L : TwoRestartPhaseCoefficientState r →L[ℝ]
      TwoRestartPhaseFactorState r) (L.symm target) = target
    exact L.apply_symm_apply target
  refine ⟨v, hcurve, ?_⟩
  rw [hvSplit, map_add, hvt, hroot]
  change (target + (k, (0 : Fin r → ℝ))).2 = target.2
  simp

end

end ProofProject
