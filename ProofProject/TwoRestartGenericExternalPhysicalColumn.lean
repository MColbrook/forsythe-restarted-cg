module

public import ProofProject.TwoRestartGeneralPhysicalNormalColumn
public import ProofProject.TwoRestartPhysicalWeightedAnalyticity
public import ProofProject.TwoRestartGenericExternalPhaseColumn
public import ProofProject.TwoRestartCurrentParametricExternalMultiplierJet

@[expose] public section


/-!
# Arbitrary-restart physical transport of an external phase column

This module contains the chart-independent decoder algebra used to transport
the generic Uvarov phase column to the current physical return.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))

private theorem scalarHopfStateJoin_split_external
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ) (B : Fin (r - 1) → ℝ)
    (e : Fin 2 → ℝ) :
    scalarHopfStateJoin hr a u B e =
      scalarHopfStateJoin hr a u B 0 +
        scalarHopfStateJoin hr 0 0 0 e := by
  change scalarHopfStateJoinCLM hr ((a, u), (B, e)) =
    scalarHopfStateJoinCLM hr ((a, u), (B, 0)) +
      scalarHopfStateJoinCLM hr ((0, 0), (0, e))
  rw [← map_add]
  congr 1
  apply Prod.ext
  · apply Prod.ext <;> simp
  · apply Prod.ext
    · funext j
      simp
    · funext g
      simp

/-! ## The physical external line -/

/-- Insert one of the two physical external masses at a displayed moving
fixed-sheet point. -/
def twoRestartCurrentPhysicalExternalStateCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) (t : ℝ) : State r :=
  twoRestartCurrentParametricPhysicalState source (q, a)
    (0, t • Pi.single g 1)

/-- The physical external line is based at the moving fixed sheet and has
the external basis vector as its velocity. -/
theorem twoRestartCurrentPhysicalExternalStateCurve_eq_affineLine
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) :
    twoRestartCurrentPhysicalExternalStateCurve source q a g =
      fun t ↦ twoRestartCurrentFixedSheetState source q a +
        t • scalarHopfStateJoin source.restart_ge_two 0 0 0
          (Pi.single g 1) := by
  funext t
  change scalarHopfStateJoin source.restart_ge_two a 0
      (fun j ↦ source.germ.criticalB q j +
        (0 : CoreDisplacement r)
          ⟨(j : ℕ) + 1, by have hr := source.restart_ge_four; omega⟩)
      (t • Pi.single g 1) = _
  simp only [Pi.zero_apply, add_zero]
  rw [scalarHopfStateJoin_split_external]
  congr 1
  change scalarHopfStateJoinCLM source.restart_ge_two
      ((0, 0), (0, t • Pi.single g 1)) =
    t • scalarHopfStateJoinCLM source.restart_ge_two
      ((0, 0), (0, Pi.single g 1))
  rw [← map_smul]
  congr 1
  apply Prod.ext
  · apply Prod.ext <;> simp
  · apply Prod.ext
    · funext j
      simp
    · funext k
      simp

@[simp] theorem twoRestartCurrentPhysicalExternalStateCurve_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) :
    twoRestartCurrentPhysicalExternalStateCurve source q a g 0 =
      twoRestartCurrentFixedSheetState source q a := by
  rw [twoRestartCurrentPhysicalExternalStateCurve_eq_affineLine]
  simp

theorem hasDerivAt_twoRestartCurrentPhysicalExternalStateCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) :
    HasDerivAt
      (twoRestartCurrentPhysicalExternalStateCurve source q a g)
      (scalarHopfStateJoin source.restart_ge_two 0 0 0
        (Pi.single g 1)) 0 := by
  rw [twoRestartCurrentPhysicalExternalStateCurve_eq_affineLine]
  simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const
    (scalarHopfStateJoin source.restart_ge_two 0 0 0
      (Pi.single g 1))).const_add
        (twoRestartCurrentFixedSheetState source q a)

/-- External physical coordinates do not change the raw core factor state. -/
theorem twoRestartCurrentScalarToRawPhase_externalStateCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) (t : ℝ) :
    twoRestartCurrentScalarToRawPhase source q
        (twoRestartCurrentPhysicalExternalStateCurve
          source q a g t) =
      twoRestartPhaseIntrinsicBase source q a := by
  apply Prod.ext
  · simp [twoRestartCurrentPhysicalExternalStateCurve,
      twoRestartCurrentParametricPhysicalState,
      twoRestartCurrentScalarToRawPhase,
      twoRestartPhaseIntrinsicBase]
  · funext j
    simp [twoRestartCurrentPhysicalExternalStateCurve,
      twoRestartCurrentParametricPhysicalState,
      twoRestartCurrentScalarToRawPhase,
      twoRestartPhaseIntrinsicBase,
      ScalarHopfLeadingGerm.equilibrium]

/-- The nonlinear current encoder sends a physical external line to the
probability-insertion line used by the generic Uvarov calculation. -/
theorem twoRestartCurrentPhysicalExternalStateCurve_toUncastWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hsource : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source)
    (g : Fin 2) (t : ℝ) :
    twoRestartCurrentIntrinsicChartToUncastWeight source hcoprime q
        (twoRestartCurrentPhysicalExternalStateCurve source q a g t) =
      fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i := by
  have hraw := twoRestartCurrentScalarToRawPhase_externalStateCurve
    source q a g t
  have hcore := twoRestartCurrentIntrinsicCoreChartToWeight_fixedSheet
    source hcoprime hq hdetQ hsource
  have hdisjoint (j : Fin (r + 2)) (k : Fin 2) :
      Fin.castAdd 2 j ≠ Fin.natAdd (r + 2) k := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  funext i
  refine Fin.addCases (motive := fun i ↦
    twoRestartCurrentIntrinsicChartToUncastWeight source hcoprime q
        (twoRestartCurrentPhysicalExternalStateCurve source q a g t) i =
      twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i) ?_ ?_ i
  · intro j
    rw [twoRestartCurrentIntrinsicChartToUncastWeight, hraw, hcore]
    fin_cases g <;>
      simp [twoRestartPhysicalRemainingMass,
        twoRestartCurrentPhysicalExternalStateCurve,
        twoRestartCurrentParametricPhysicalState,
        twoRestartExternalInsertionDirection,
        twoRestartUncastExternalIndex, hdisjoint] <;> ring
  · intro k
    rw [twoRestartCurrentIntrinsicChartToUncastWeight]
    simp only [Fin.append_right]
    fin_cases g <;> fin_cases k <;>
      simp [twoRestartCurrentPhysicalExternalStateCurve,
        twoRestartCurrentParametricPhysicalState,
        twoRestartExternalBaseWeight,
        SpectralElevatableHopfConfiguration.coreFaceWeight,
        twoRestartExternalInsertionDirection,
        twoRestartUncastExternalIndex]

/-- Fixed-index form of the same exact encoder line. -/
theorem twoRestartCurrentPhysicalExternalStateCurve_toWeight
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hsource : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source)
    (g : Fin 2) (t : ℝ) :
    twoRestartCurrentIntrinsicChartToWeight source hcoprime q
        (twoRestartCurrentPhysicalExternalStateCurve source q a g t) =
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i) ∘
        twoRestartWeightIndexEquiv r := by
  exact congrArg (fun w ↦ w ∘ twoRestartWeightIndexEquiv r)
    (twoRestartCurrentPhysicalExternalStateCurve_toUncastWeight
      source hcoprime hq hdetQ hsource g t)

/-! ## Exact output normalization -/

/-- On the regular locus, the two probability normalizations in the degree-`r` return collapse to one normalization of the generic product
shape. -/
theorem generalSquaredWeightMap_twice_eq_normalized_twoRestartReturnShape
    {r : ℕ} {ι : Type*} [Fintype ι] {lam w : ι → ℝ}
    (_hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0)
    (henergy : canonicalMonicEnergy r lam w ≠ 0)
    (hdetRaw : (finiteMomentGram r lam
      (twoRestartUnnormalizedNextWeight r lam w)).det ≠ 0)
    (hdetFirst : (finiteMomentGram r lam
      (generalSquaredWeightMap r lam w)).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial r lam
      (generalSquaredWeightMap r lam w)).eval 0 ≠ 0) :
    generalSquaredWeightMap r lam
        (generalSquaredWeightMap r lam w) =
      fun i ↦ twoRestartUnnormalizedReturnShape r lam w i /
        ∑ j, twoRestartUnnormalizedReturnShape r lam w j := by
  let raw := twoRestartUnnormalizedNextWeight r lam w
  let E := canonicalMonicEnergy r lam w
  let first := generalMonicSquaredWeightMap r lam w
  have hfirstLiteral : generalSquaredWeightMap r lam w = first :=
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap r lam w hzero
  have hfirstScale : first = fun i ↦ E⁻¹ * raw i := by
    funext i
    simp only [first, E, raw, generalMonicSquaredWeightMap,
      twoRestartUnnormalizedNextWeight]
    field_simp [henergy]
  have hdetScaled :
      (finiteMomentGram r lam (fun i ↦ E⁻¹ * raw i)).det ≠ 0 := by
    simpa only [← hfirstScale, ← hfirstLiteral] using hdetFirst
  calc
    generalSquaredWeightMap r lam
        (generalSquaredWeightMap r lam w) =
        generalMonicSquaredWeightMap r lam
          (generalSquaredWeightMap r lam w) :=
      generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
        r lam (generalSquaredWeightMap r lam w) hzeroFirst
    _ = generalMonicSquaredWeightMap r lam
          (fun i ↦ E⁻¹ * raw i) := by rw [hfirstLiteral, hfirstScale]
    _ = generalMonicSquaredWeightMap r lam raw :=
      generalMonicSquaredWeightMap_commonScale
        (inv_ne_zero henergy) hdetRaw hdetScaled
    _ = fun i ↦ twoRestartUnnormalizedReturnShape r lam w i /
          ∑ j, twoRestartUnnormalizedReturnShape r lam w j := by
      funext i
      have hnum (j : ι) :
          raw j * (canonicalMonicPolynomial r lam raw).eval (lam j) ^ 2 =
            twoRestartUnnormalizedReturnShape r lam w j := by
        simp only [raw, twoRestartUnnormalizedNextWeight,
          twoRestartUnnormalizedReturnShape]
        ring
      simp only [generalMonicSquaredWeightMap, canonicalMonicEnergy]
      rw [hnum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact hnum j

/-- Fixed-index exact return of the probability-insertion line, expressed
as the normalized generic product shape on the uncast support. -/
theorem twoRestartExactSquaredWeightReturn_externalLine_eq_normalizedShape
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a t : ℝ} {g : Fin 2}
    (hdet : (finiteMomentGram r (source.uncastSpectrumAt q)
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i)).det ≠ 0)
    (hzero : (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i)).eval 0 ≠ 0)
    (henergy : canonicalMonicEnergy r (source.uncastSpectrumAt q)
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i) ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i))).det ≠ 0)
    (hdetFirst : (finiteMomentGram r (source.uncastSpectrumAt q)
      (generalSquaredWeightMap r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i))).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
      (generalSquaredWeightMap r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i))).eval 0 ≠ 0) :
    spectralExactSquaredWeightReturn source q
        ((fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i) ∘
          twoRestartWeightIndexEquiv r) =
      (fun i ↦ twoRestartUnnormalizedReturnShape r
            (source.uncastSpectrumAt q)
            (fun j ↦ twoRestartExternalBaseWeight source q a j +
              t * twoRestartExternalInsertionDirection
                (twoRestartExternalBaseWeight source q a)
                (twoRestartUncastExternalIndex g) j) i /
          ∑ k, twoRestartUnnormalizedReturnShape r
            (source.uncastSpectrumAt q)
            (fun j ↦ twoRestartExternalBaseWeight source q a j +
              t * twoRestartExternalInsertionDirection
                (twoRestartExternalBaseWeight source q a)
                (twoRestartUncastExternalIndex g) j) k) ∘
        twoRestartWeightIndexEquiv r := by
  let e := twoRestartWeightIndexEquiv r
  let w : TwoRestartUncastWeight r := fun i ↦
    twoRestartExternalBaseWeight source q a i +
      t * twoRestartExternalInsertionDirection
        (twoRestartExternalBaseWeight source q a)
        (twoRestartUncastExternalIndex g) i
  have hnormalized :=
    generalSquaredWeightMap_twice_eq_normalized_twoRestartReturnShape
      (r := r) (lam := source.uncastSpectrumAt q) (w := w)
      hdet hzero henergy hdetRaw hdetFirst hzeroFirst
  unfold spectralExactSquaredWeightReturn
  rw [show source.spectrumAt q = source.uncastSpectrumAt q ∘ e by rfl,
    generalSquaredWeightMap_comp_equiv e,
    generalSquaredWeightMap_comp_equiv e]
  exact congrArg (fun W ↦ W ∘ e) hnormalized

/-- Full-mass normalization followed by current-chart core normalization
cancels the full normalization, leaving normalization only on the core
restriction. -/
theorem twoRestartCurrentNormalizeUncastCoreWeight_normalizedShape
    {r : ℕ} {W : TwoRestartUncastWeight r}
    (hfull : (∑ i, W i) ≠ 0)
    (hcore : (∑ i : Fin (r + 2), W (Fin.castAdd 2 i)) ≠ 0) :
    twoRestartCurrentNormalizeUncastCoreWeight
        (fun i ↦ W i / ∑ j, W j) =
      fun i ↦ W (Fin.castAdd 2 i) /
        ∑ j : Fin (r + 2), W (Fin.castAdd 2 j) := by
  let coreSum := ∑ i : Fin (r + 2), W (Fin.castAdd 2 i)
  let externalSum := ∑ g : Fin 2, W (Fin.natAdd (r + 2) g)
  have hsplit : (∑ i, W i) = coreSum + externalSum := by
    simpa only [coreSum, externalSum] using
      (Fin.sum_univ_add W)
  have htotal : coreSum + externalSum ≠ 0 := by
    rw [← hsplit]
    exact hfull
  have hremaining :
      1 - ∑ g : Fin 2, W (Fin.natAdd (r + 2) g) / (∑ i, W i) =
        coreSum / (∑ i, W i) := by
    rw [← Finset.sum_div, hsplit]
    field_simp [htotal]
    ring
  funext i
  unfold twoRestartCurrentNormalizeUncastCoreWeight
    twoRestartUncastExternalWeight twoRestartUncastCoreWeight
  rw [hremaining]
  dsimp only [coreSum]
  field_simp [hfull, hcore]

/-- Normalize the full two-block return shape. -/
def twoRestartExternalNormalizedReturnedWeightCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) (t : ℝ) : TwoRestartUncastWeight r :=
  let W := twoRestartUnnormalizedReturnShape r
    (source.uncastSpectrumAt q)
    (fun i ↦ twoRestartExternalBaseWeight source q a i +
      t * twoRestartExternalInsertionDirection
        (twoRestartExternalBaseWeight source q a)
        (twoRestartUncastExternalIndex g) i)
  fun i ↦ W i / ∑ j, W j

/-- The full normalization cancels when the current decoder restricts and
renormalizes the returned core block. -/
theorem twoRestartCurrentNormalizeUncastCoreWeight_externalReturnedCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a t : ℝ} {g : Fin 2}
    (hfull : (∑ i, twoRestartUnnormalizedReturnShape r
      (source.uncastSpectrumAt q)
      (fun j ↦ twoRestartExternalBaseWeight source q a j +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) j) i) ≠ 0)
    (hcore : (∑ i : Fin (r + 2),
      twoRestartUnnormalizedReturnShape r
        (source.uncastSpectrumAt q)
        (fun j ↦ twoRestartExternalBaseWeight source q a j +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) j)
        (Fin.castAdd 2 i)) ≠ 0) :
    twoRestartCurrentNormalizeUncastCoreWeight
        (twoRestartExternalNormalizedReturnedWeightCurve
          source q a g t) =
      twoRestartExternalNormalizedReturnedCoreCurve
        source q a g t := by
  let W : TwoRestartUncastWeight r := fun i ↦
    twoRestartUnnormalizedReturnShape r
      (source.uncastSpectrumAt q)
      (fun j ↦ twoRestartExternalBaseWeight source q a j +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) j) i
  have hnormalize :=
    twoRestartCurrentNormalizeUncastCoreWeight_normalizedShape
      (W := W) hfull hcore
  unfold twoRestartExternalNormalizedReturnedWeightCurve
  rw [hnormalize]
  funext i
  simp only [twoRestartExternalNormalizedReturnedCoreCurve,
    twoRestartExternalUnnormalizedReturnedCoreCurve]
  rw [← Finset.sum_div]
  dsimp only [W]
  exact (div_div_div_cancel_right₀
    (pow_ne_zero 2 source.C0_pos.ne') _ _).symm

/-- Near a regular fixed sheet, the decoder's core normalization agrees
with the normalized Uvarov returned-core curve. -/
theorem eventually_twoRestartCurrentNormalizeUncastCoreWeight_externalReturnedCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    (fun t ↦ twoRestartCurrentNormalizeUncastCoreWeight
      (twoRestartExternalNormalizedReturnedWeightCurve
        source q a g t)) =ᶠ[nhds 0]
      twoRestartExternalNormalizedReturnedCoreCurve
        source q a g := by
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  let shape : ℝ → TwoRestartUncastWeight r := fun t ↦
    twoRestartUnnormalizedReturnShape r lam
      (fun i ↦ w i + t * z i)
  have hdetPFull : (finiteMomentGram r lam w).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2 (twoRestartPhasePWeight source q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetP
  have hshape : ∃ dshape : TwoRestartUncastWeight r,
      HasDerivAt shape dshape 0 := by
    let raw := twoRestartUnnormalizedNextWeight r lam w
    let zraw := twoRestartUnnormalizedNextWeightVariation r lam w z
    let P := canonicalMonicPolynomial r lam w
    let p := twoRestartGeneralMonicVariation r lam w z
    let Q := canonicalMonicPolynomial r lam raw
    let qJet := twoRestartGeneralMonicVariation r lam raw zraw
    refine ⟨fun i ↦ z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
      2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
        (p.eval (lam i) * Q.eval (lam i) +
          P.eval (lam i) * qJet.eval (lam i)), ?_⟩
    simpa only [shape, lam, w, z, raw, zraw, P, p, Q, qJet] using
      hasDerivAt_twoRestartUnnormalizedReturnShape_affineLine
        (lam := lam) (w := w) (z := z) hdetPFull hdetRaw
  obtain ⟨dshape, hshape⟩ := hshape
  have hfullContinuous : ContinuousAt (fun t ↦ ∑ i, shape t i) 0 := by
    have hcoord (i : Fin (r + 4)) : ContinuousAt (fun t ↦ shape t i) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) i).continuous.continuousAt.comp
        hshape.continuousAt)
    fun_prop
  have hcoreContinuous : ContinuousAt
      (fun t ↦ ∑ i : Fin (r + 2), shape t (Fin.castAdd 2 i)) 0 := by
    have hcoord (i : Fin (r + 2)) : ContinuousAt
        (fun t ↦ shape t (Fin.castAdd 2 i)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 2 i)
        ).continuous.continuousAt.comp hshape.continuousAt)
    fun_prop
  have hreturnedZero :=
    twoRestartExternalUnnormalizedReturnedCoreCurve_zero
      source hq g hdetP hdetQ hdetRaw
  have hcoreZero : (∑ i : Fin (r + 2),
      shape 0 (Fin.castAdd 2 i)) = source.C0 ^ 2 := by
    have hcoord (i : Fin (r + 2)) :
        shape 0 (Fin.castAdd 2 i) =
          twoRestartPhasePWeight source q a i * source.C0 ^ 2 := by
      have hi := congrFun hreturnedZero i
      change shape 0 (Fin.castAdd 2 i) / source.C0 ^ 2 =
        twoRestartPhasePWeight source q a i at hi
      exact (div_eq_iff (pow_ne_zero 2 source.C0_pos.ne')).mp hi
    calc
      (∑ i : Fin (r + 2), shape 0 (Fin.castAdd 2 i)) =
          ∑ i : Fin (r + 2),
            twoRestartPhasePWeight source q a i * source.C0 ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord i
      _ = (∑ i : Fin (r + 2),
          twoRestartPhasePWeight source q a i) * source.C0 ^ 2 := by
        rw [Finset.sum_mul]
      _ = source.C0 ^ 2 := by
        rw [twoRestartPhasePWeight_sum source hq a, one_mul]
  have hfullZero : (∑ i, shape 0 i) = source.C0 ^ 2 := by
    rw [show (∑ i, shape 0 i) =
        (∑ i : Fin (r + 2), shape 0 (Fin.castAdd 2 i)) +
          ∑ k : Fin 2, shape 0 (Fin.natAdd (r + 2) k) by
      simpa using Fin.sum_univ_add (shape 0)]
    rw [hcoreZero]
    have hext : (∑ k : Fin 2,
        shape 0 (Fin.natAdd (r + 2) k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk : w (Fin.natAdd (r + 2) k) = 0 := by
        simpa only [w, twoRestartUncastExternalIndex] using
          twoRestartExternalBaseWeight_external source q a k
      simp [shape, twoRestartUnnormalizedReturnShape, hk]
    rw [hext, add_zero]
  have efull : ∀ᶠ t in nhds (0 : ℝ), (∑ i, shape t i) ≠ 0 := by
    apply hfullContinuous.eventually_ne
    rw [hfullZero]
    exact pow_ne_zero 2 source.C0_pos.ne'
  have ecore : ∀ᶠ t in nhds (0 : ℝ),
      (∑ i : Fin (r + 2), shape t (Fin.castAdd 2 i)) ≠ 0 := by
    apply hcoreContinuous.eventually_ne
    rw [hcoreZero]
    exact pow_ne_zero 2 source.C0_pos.ne'
  filter_upwards [efull, ecore] with t htfull htcore
  exact twoRestartCurrentNormalizeUncastCoreWeight_externalReturnedCurve
    source htfull htcore

/-! ## Exact physical return of the external line -/

/-- On the open regular locus for both squared-weight blocks, the physical return of the external line is the full normalized returned shape. -/
theorem eventually_twoRestartCurrentIntrinsicPhysicalReturn_externalLine
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hsource : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source)
    (g : Fin 2)
    (hdet : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i)).det ≠ 0)
    (hzero : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i)).eval 0 ≠ 0)
    (henergy : ∀ᶠ t in nhds (0 : ℝ),
      canonicalMonicEnergy r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i) ≠ 0)
    (hdetRaw : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram r (source.uncastSpectrumAt q)
        (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
          (fun i ↦ twoRestartExternalBaseWeight source q a i +
            t * twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g) i))).det ≠ 0)
    (hdetFirst : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram r (source.uncastSpectrumAt q)
        (generalSquaredWeightMap r (source.uncastSpectrumAt q)
          (fun i ↦ twoRestartExternalBaseWeight source q a i +
            t * twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g) i))).det ≠ 0)
    (hzeroFirst : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
        (generalSquaredWeightMap r (source.uncastSpectrumAt q)
          (fun i ↦ twoRestartExternalBaseWeight source q a i +
            t * twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g) i))).eval 0 ≠ 0) :
    (fun t ↦ twoRestartCurrentIntrinsicPhysicalReturn
      source hcoprime q
        (twoRestartCurrentPhysicalExternalStateCurve
          source q a g t)) =ᶠ[nhds 0]
      fun t ↦ twoRestartCurrentIntrinsicUncastWeightToChart source q
        (twoRestartExternalNormalizedReturnedWeightCurve
          source q a g t) := by
  filter_upwards [hdet, hzero, henergy, hdetRaw, hdetFirst, hzeroFirst]
    with t ht hz he hr hf hzf
  unfold twoRestartCurrentIntrinsicPhysicalReturn
  rw [twoRestartCurrentPhysicalExternalStateCurve_toWeight
    source hcoprime hq hdetQ hsource]
  rw [twoRestartExactSquaredWeightReturn_externalLine_eq_normalizedShape
    source ht hz he hr hf hzf]
  unfold twoRestartCurrentIntrinsicWeightToChart
  congr 2

/-- The decoded returned-core coefficient curve is based at the displayed
fixed-sheet coefficient point. -/
theorem twoRestartExternalReturnedCoreCoefficientCurve_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    twoRestartExternalReturnedCoreCoefficientCurve source q a g 0 =
      twoRestartPhaseCoefficientBase source q a := by
  rw [twoRestartExternalReturnedCoreCoefficientCurve,
    twoRestartExternalNormalizedReturnedCoreCurve_zero
      source hq g hdetP hdetQ hdetRaw,
    ← twoRestartPhaseCoefficientChartToWeight_base source hq a]
  apply twoRestartPhaseWeightToCoefficientChart_chartToWeight hq
  · intro i
    change (twoRestartPhaseIncomingPolynomial
      (twoRestartPhaseCoefficientBase source q a)).eval
        (source.germ.coreRoot q i) ≠ 0
    rw [twoRestartPhaseCoefficientBase_incoming source hq a]
    exact source.core_P_eval_ne_zero hq i
  · change (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a
        (twoRestartPhaseIncomingPolynomial
          (twoRestartPhaseCoefficientBase source q a)) i) ≠ 0
    rw [twoRestartPhaseCoefficientBase_incoming source hq a]
    exact twoRestartPhaseCoefficientRawWeight_P_sum_ne_zero source hq a
  · rw [twoRestartPhaseCoefficientChartToWeight_base source hq a]
    exact hdetP

/-- A basis external displacement has precisely the named source normal and
tangent response. -/
theorem twoRestartCurrentExternalCoreResponse_single
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) :
    twoRestartCurrentExternalCoreResponse source (q, a)
        (Pi.single g 1) =
      (twoRestartFullCoreFactorDirection source.restart_ge_two
        (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
          q a g)
      (source.germ.tangent q a g)).2 := by
  classical
  unfold twoRestartCurrentExternalCoreResponse
  have hnormal : (∑ k : Fin 2,
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
        q a k * (Pi.single g 1 : Fin 2 → ℝ) k) =
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot
        q a g := by fin_cases g <;> simp
  have htangent (j : Fin (r - 1)) : (∑ k : Fin 2,
      source.germ.tangent q a k j * (Pi.single g 1 : Fin 2 → ℝ) k) =
      source.germ.tangent q a g j := by fin_cases g <;> simp
  simp only [hnormal, htangent, twoRestartNormalVectorCLM_apply]
  let target := twoRestartFullCoreFactorDirection
    source.restart_ge_two
      (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
      (source.germ.tangent q a g)
  have hU : target.2
      (twoRestartNormalUIndex source.restart_ge_two) =
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g := by
    change target.2 ⟨0, by have hr := source.restart_ge_four; omega⟩ = _
    simpa only [target] using twoRestartFullCoreFactorDirection_U
      source.restart_ge_two
        (scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g)
        (source.germ.tangent q a g)
  have hB (j : Fin (r - 1)) : target.2
      (twoRestartNormalBIndex source.restart_ge_two j) =
      source.germ.tangent q a g j := by
    simp [target, twoRestartFullCoreFactorDirection,
      twoRestartNormalBIndex]
  rw [← hU]
  simp_rw [← hB]
  exact twoRestartNormalVector_stateJoin_of_normal
    source.restart_ge_two 0 target.2 0

set_option maxHeartbeats 12000000 in
/-- The normal projection of the physical return has exactly the
source's named external basis column at every point satisfying the displayed
open regularity hypotheses. -/
theorem hasDerivAt_twoRestartCurrentIntrinsicPhysicalReturn_externalNormal
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} (hq : q ∈ source.parameterDomain)
    (hcoprimeAt : IsCoprime (source.P q) (source.Q q))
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
        (twoRestartExternalBaseWeight source q a))).det ≠ 0)
    (hsource : (q, twoRestartPhaseCoefficientBase source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source)
    (hdet : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i)).det ≠ 0)
    (hzero : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i)).eval 0 ≠ 0)
    (henergy : ∀ᶠ t in nhds (0 : ℝ),
      canonicalMonicEnergy r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i) ≠ 0)
    (hdetRaw' : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram r (source.uncastSpectrumAt q)
        (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
          (fun i ↦ twoRestartExternalBaseWeight source q a i +
            t * twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g) i))).det ≠ 0)
    (hdetFirst : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram r (source.uncastSpectrumAt q)
        (generalSquaredWeightMap r (source.uncastSpectrumAt q)
          (fun i ↦ twoRestartExternalBaseWeight source q a i +
            t * twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g) i))).det ≠ 0)
    (hzeroFirst : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
        (generalSquaredWeightMap r (source.uncastSpectrumAt q)
          (fun i ↦ twoRestartExternalBaseWeight source q a i +
            t * twoRestartExternalInsertionDirection
              (twoRestartExternalBaseWeight source q a)
              (twoRestartUncastExternalIndex g) i))).eval 0 ≠ 0) :
    HasDerivAt
      (fun t ↦ twoRestartNormalVectorCLM source
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q
          (twoRestartCurrentPhysicalExternalStateCurve
            source q a g t)))
      (twoRestartCurrentExternalCoreResponse source (q, a)
        (Pi.single g 1)) 0 := by
  obtain ⟨v, hv, hphaseSnd⟩ :=
    twoRestartExternalReturnedPhaseCoordinateJet source hq ha hcoprimeAt
      g hPa hQa hxa hdetP hdetQ hdetRaw
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let coeffCurve :=
    twoRestartExternalReturnedCoreCoefficientCurve source q a g
  let phase := twoRestartPhaseCoordinateMap source q
  let phaseCurve : ℝ → TwoRestartPhaseFactorState r := fun t ↦
    phase (coeffCurve t)
  let d := (fderiv ℝ phase c₀) v
  have hcoeffZero : coeffCurve 0 = c₀ := by
    simpa only [coeffCurve, c₀] using
      twoRestartExternalReturnedCoreCoefficientCurve_zero
        source hq g hdetP hdetQ hdetRaw
  have hphase : HasDerivAt phaseCurve d 0 := by
    change HasDerivAt (phase ∘ coeffCurve) d 0
    exact (twoRestartPhaseCoordinateMap_analyticAt_base
      source hq a hdetQ).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hv hcoeffZero.symm
  let decoded : ℝ → State r := fun t ↦
    twoRestartCurrentRawPhaseToScalar source q (phaseCurve t) 0
  have hdecodedRaw : HasDerivAt decoded
      (twoRestartCurrentRawPhaseDirectionToScalar source d) 0 := by
    simpa only [decoded] using
      hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp
        source q hphase (by rfl)
  have hdecoded : HasDerivAt
      (fun t ↦ twoRestartNormalVectorCLM source (decoded t)) d.2 0 := by
    have ht := (twoRestartNormalVectorCLM source).hasFDerivAt
      |>.comp_hasDerivAt 0 hdecodedRaw
    apply ht.congr_deriv
    rw [twoRestartNormalVectorCLM_apply]
    exact twoRestartNormalVector_stateJoin_of_normal
      source.restart_ge_two d.1 d.2 0
  have hdecodedNamed : HasDerivAt
      (fun t ↦ twoRestartNormalVectorCLM source (decoded t))
      (twoRestartCurrentExternalCoreResponse source (q, a)
        (Pi.single g 1)) 0 := by
    apply hdecoded.congr_deriv
    rw [hphaseSnd]
    exact (twoRestartCurrentExternalCoreResponse_single
      source q a g).symm
  have hphysical :=
    eventually_twoRestartCurrentIntrinsicPhysicalReturn_externalLine
      source hcoprime hq hdetQ hsource g hdet hzero henergy hdetRaw'
        hdetFirst hzeroFirst
  have hnormalization :=
    eventually_twoRestartCurrentNormalizeUncastCoreWeight_externalReturnedCurve
      source hq g hdetP hdetQ hdetRaw
  have hdecoder :
      (fun t ↦ twoRestartNormalVectorCLM source
        (twoRestartCurrentIntrinsicUncastWeightToChart source q
          (twoRestartExternalNormalizedReturnedWeightCurve
            source q a g t))) =ᶠ[nhds 0]
      fun t ↦ twoRestartNormalVectorCLM source (decoded t) := by
    filter_upwards [hnormalization] with t ht
    simp only [twoRestartCurrentIntrinsicUncastWeightToChart,
      twoRestartCurrentIntrinsicCoreWeightToChart, decoded, phaseCurve,
      phase, coeffCurve,
      twoRestartExternalReturnedCoreCoefficientCurve]
    rw [ht]
    simp only [twoRestartNormalVectorCLM_apply,
      twoRestartCurrentRawPhaseToScalar_normal]
  apply hdecodedNamed.congr_of_eventuallyEq
  exact hphysical.fun_comp
      (fun z ↦ twoRestartNormalVectorCLM source z) |>.trans hdecoder

/-! ## Automatic regularity of an external line -/

/-- The six open conditions required by the exact two-block normalization
along a external insertion. -/
structure TwoRestartExternalLineRegularity
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (g : Fin 2) : Prop where
  momentGram : ∀ᶠ t in nhds (0 : ℝ),
    (finiteMomentGram r (source.uncastSpectrumAt q)
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i)).det ≠ 0
  monicZero : ∀ᶠ t in nhds (0 : ℝ),
    (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i)).eval 0 ≠ 0
  monicEnergy : ∀ᶠ t in nhds (0 : ℝ),
    canonicalMonicEnergy r (source.uncastSpectrumAt q)
      (fun i ↦ twoRestartExternalBaseWeight source q a i +
        t * twoRestartExternalInsertionDirection
          (twoRestartExternalBaseWeight source q a)
          (twoRestartUncastExternalIndex g) i) ≠ 0
  rawMomentGram : ∀ᶠ t in nhds (0 : ℝ),
    (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i))).det ≠ 0
  firstMomentGram : ∀ᶠ t in nhds (0 : ℝ),
    (finiteMomentGram r (source.uncastSpectrumAt q)
      (generalSquaredWeightMap r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i))).det ≠ 0
  firstMonicZero : ∀ᶠ t in nhds (0 : ℝ),
    (canonicalMonicPolynomial r (source.uncastSpectrumAt q)
      (generalSquaredWeightMap r (source.uncastSpectrumAt q)
        (fun i ↦ twoRestartExternalBaseWeight source q a i +
          t * twoRestartExternalInsertionDirection
            (twoRestartExternalBaseWeight source q a)
            (twoRestartUncastExternalIndex g) i))).eval 0 ≠ 0

private theorem twoRestart_finiteMomentGram_const_mul_det_ne_zero
    {J : Type*} [Fintype J] {r : ℕ} {lam v : J → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hdet : (finiteMomentGram r lam v).det ≠ 0) :
    (finiteMomentGram r lam (fun i ↦ c * v i)).det ≠ 0 := by
  have hmatrix : finiteMomentGram r lam (fun i ↦ c * v i) =
      c • finiteMomentGram r lam v := by
    ext j k
    unfold finiteMomentGram
    change (∑ i, c * v i * lam i ^ ((j : ℕ) + (k : ℕ))) =
      c * ∑ i, v i * lam i ^ ((j : ℕ) + (k : ℕ))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hmatrix, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hdet

set_option maxHeartbeats 8000000 in
/-- Every regular displayed `P/Q` fixed sheet has a regular external
line for either external mode. -/
theorem twoRestartExternalLineRegularity_of_fixedSheet
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ source.parameterDomain) (g : Fin 2)
    (hPzero : (source.P q).eval 0 ≠ 0)
    (hQzero : (source.Q q).eval 0 ≠ 0)
    (hdetP : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePWeight source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r (source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight source q a))).det ≠ 0) :
    TwoRestartExternalLineRegularity source q a g := by
  let lam := source.uncastSpectrumAt q
  let w := twoRestartExternalBaseWeight source q a
  let wQ : TwoRestartUncastWeight r := source.coreFaceWeight
    (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)
  let z := twoRestartExternalInsertionDirection w
    (twoRestartUncastExternalIndex g)
  let line : ℝ → TwoRestartUncastWeight r := fun t i ↦ w i + t * z i
  let rawLine : ℝ → TwoRestartUncastWeight r := fun t ↦
    twoRestartUnnormalizedNextWeight r lam (line t)
  let firstLine : ℝ → TwoRestartUncastWeight r := fun t ↦
    generalSquaredWeightMap r lam (line t)
  have hdetPFull : (finiteMomentGram r lam w).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2 (twoRestartPhasePWeight source q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetP
  have hdetQFull : (finiteMomentGram r lam wQ).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q))
      (appendZeroWeight 2
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a))).det ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetQ
  have hPcanonical : canonicalMonicPolynomial r lam w = source.P q := by
    simpa only [lam, w] using
      twoRestartCanonicalMonicPolynomial_externalBaseWeight
        source hq a hdetP
  have hrawBase : twoRestartUnnormalizedNextWeight r lam w =
      fun i ↦ source.C0 * wQ i := by
    simpa only [lam, w, wQ] using
      twoRestartUnnormalizedNextWeight_externalBaseWeight
        source hq a hdetP
  have hsumQ : ∑ i : Fin (r + 2),
      scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i = 1 := by
    let factor := twoRestartScalarFactorAt source q hq
    rw [show (∑ i : Fin (r + 2),
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a i) =
        ∑ i : Fin (r + 2),
          factor.phaseWeightQ source.restart_ge_two a i by
      apply Finset.sum_congr rfl
      intro i _
      simp only [factor, ScalarEqualityFactorConfiguration.phaseWeightQ,
        scalarHopfPhaseWeightQ]
      rw [twoRestartScalarFactorAt_coreRoot source hq i,
        twoRestartScalarFactorAt_delta source hq]
      rfl]
    exact factor.phaseWeightQ_sum_eq_one source.restart_ge_two a
  have henergyP : canonicalMonicEnergy r lam w = source.C0 := by
    have hsumWQ : (∑ i, wQ i) = 1 := by
      simp [wQ, SpectralElevatableHopfConfiguration.coreFaceWeight,
        Fin.sum_univ_add, hsumQ]
    calc
      canonicalMonicEnergy r lam w =
          ∑ i, twoRestartUnnormalizedNextWeight r lam w i := by
        rfl
      _ = ∑ i, source.C0 * wQ i := congrArg
        (fun W : TwoRestartUncastWeight r ↦ ∑ i, W i) hrawBase
      _ = source.C0 := by rw [← Finset.mul_sum, hsumWQ, mul_one]
  have hresidualEnergyP : canonicalResidualEnergy r lam w ≠ 0 := by
    have heq : canonicalResidualEnergy r lam w =
        ((canonicalMonicPolynomial r lam w).eval 0)⁻¹ ^ 2 *
          canonicalMonicEnergy r lam w := by
      unfold canonicalResidualEnergy canonicalMonicEnergy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [canonicalResidualPolynomial_eval]
      simp only [← canonicalMonicPolynomial_eval]
      ring
    rw [heq, hPcanonical, henergyP]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hPzero)) source.C0_pos.ne'
  have hfirstBase : firstLine 0 = wQ := by
    change generalSquaredWeightMap r lam (line 0) = wQ
    rw [show line 0 = w by funext i; simp [line]]
    rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      r lam w (by simpa only [hPcanonical] using hPzero)]
    funext i
    unfold generalMonicSquaredWeightMap
    change twoRestartUnnormalizedNextWeight r lam w i /
      canonicalMonicEnergy r lam w = wQ i
    rw [hrawBase, henergyP]
    exact mul_div_cancel_left₀ _ source.C0_pos.ne'
  have hQcanonical : canonicalMonicPolynomial r lam wQ = source.Q q := by
    have hrawCanonical :=
      twoRestartCanonicalMonicPolynomial_externalNextWeight
        source hq a hdetP hdetQ hdetRaw
    have hscale := canonicalMonicPolynomial_commonScale source.C0_pos.ne'
      hdetQFull
      (twoRestart_finiteMomentGram_const_mul_det_ne_zero
        source.C0_pos.ne' hdetQFull)
    rw [← hscale]
    simpa only [lam, w, wQ, hrawBase] using hrawCanonical
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hlineZero : line 0 = w := by funext i; simp [line]
  have hrawLine : HasDerivAt rawLine
      (twoRestartUnnormalizedNextWeightVariation r lam w z) 0 := by
    simpa only [rawLine, line] using
      hasDerivAt_twoRestartUnnormalizedNextWeight_affineLine
        (lam := lam) (w := w) (z := z) hdetPFull
  have hrawLineZero : rawLine 0 =
      twoRestartUnnormalizedNextWeight r lam w := by
    change twoRestartUnnormalizedNextWeight r lam (line 0) = _
    rw [show line 0 = w by exact hlineZero]
  have hfirstAnalytic : AnalyticAt ℝ
      (fun v : TwoRestartUncastWeight r ↦
        generalSquaredWeightMap r lam v) w :=
    analyticAt_generalSquaredWeightMap r lam hdetPFull
      (by simpa only [hPcanonical] using hPzero) hresidualEnergyP
  have hfirstLine : HasDerivAt firstLine
      ((fderiv ℝ (fun v : TwoRestartUncastWeight r ↦
        generalSquaredWeightMap r lam v) w) z) 0 := by
    exact hfirstAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  refine
    { momentGram := ?_
      monicZero := ?_
      monicEnergy := ?_
      rawMomentGram := ?_
      firstMomentGram := ?_
      firstMonicZero := ?_ }
  · have hc := (contDiff_finiteMomentGram_det r lam).continuous.continuousAt.comp
      hline.continuousAt
    apply hc.eventually_ne
    change (finiteMomentGram r lam (line 0)).det ≠ 0
    rw [hlineZero]
    exact hdetPFull
  · have hc := (analyticAt_canonicalMonicPolynomial_eval r lam hdetPFull 0
      ).continuousAt.comp_of_eq hline.continuousAt hlineZero
    apply hc.eventually_ne
    change (canonicalMonicPolynomial r lam (line 0)).eval 0 ≠ 0
    rw [hlineZero, hPcanonical]
    exact hPzero
  · have hc := (analyticAt_canonicalMonicEnergy r lam hdetPFull).continuousAt
      |>.comp_of_eq hline.continuousAt hlineZero
    apply hc.eventually_ne
    change canonicalMonicEnergy r lam (line 0) ≠ 0
    rw [hlineZero, henergyP]
    exact source.C0_pos.ne'
  · have hc := (contDiff_finiteMomentGram_det r lam).continuous.continuousAt.comp
      hrawLine.continuousAt
    apply hc.eventually_ne
    change (finiteMomentGram r lam (rawLine 0)).det ≠ 0
    rw [hrawLineZero]
    simpa only [lam, w] using hdetRaw
  · have hc := (contDiff_finiteMomentGram_det r lam).continuous.continuousAt.comp
      hfirstLine.continuousAt
    apply hc.eventually_ne
    change (finiteMomentGram r lam (firstLine 0)).det ≠ 0
    rw [hfirstBase]
    exact hdetQFull
  · have hc := (analyticAt_canonicalMonicPolynomial_eval r lam hdetQFull 0
      ).continuousAt.comp_of_eq hfirstLine.continuousAt hfirstBase
    apply hc.eventually_ne
    change (canonicalMonicPolynomial r lam (firstLine 0)).eval 0 ≠ 0
    rw [hfirstBase, hQcanonical]
    exact hQzero

/-! ## FDeriv columns and the moving parameter collar -/

/-- Pointwise fderiv form of the exact basis external column. -/
theorem fderiv_twoRestartCurrentParametricPhysicalReturn_externalNormal_single
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    {q a : ℝ} (hq : q ∈ configuration.source.parameterDomain)
    (hcoprimeAt : IsCoprime (configuration.source.P q)
      (configuration.source.Q q))
    (ha : a ∈ configuration.source.recoveryDomain) (g : Fin 2)
    (hPa : (configuration.source.P q).eval a ≠ 0)
    (hQa : (configuration.source.Q q).eval a ≠ 0)
    (hxa : ∀ i, configuration.source.germ.coreRoot q i ≠ a)
    (hdetP : (finiteMomentGram r (configuration.source.germ.coreRoot q)
      (twoRestartPhasePWeight configuration.source q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram r (configuration.source.germ.coreRoot q)
      (scalarHopfPhaseWeightQ configuration.source.P
        configuration.source.germ.coreRoot q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (configuration.source.uncastSpectrumAt q)
      (twoRestartUnnormalizedNextWeight r
        (configuration.source.uncastSpectrumAt q)
        (twoRestartExternalBaseWeight configuration.source q a))).det ≠ 0)
    (hsource : (q, twoRestartPhaseCoefficientBase
        configuration.source q a) ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        configuration.source configuration.phase_coprime).source)
    (hline : TwoRestartExternalLineRegularity
      configuration.source q a g)
    (hdiff : DifferentiableAt ℝ
      (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
        twoRestartNormalVectorCLM configuration.source
          (twoRestartCurrentParametricPhysicalReturn
            configuration (q, a) w)) 0) :
    (fderiv ℝ
      (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
        twoRestartNormalVectorCLM configuration.source
          (twoRestartCurrentParametricPhysicalReturn
            configuration (q, a) w)) 0)
        (0, Pi.single g 1) =
      twoRestartCurrentExternalCoreResponse configuration.source
        (q, a) (Pi.single g 1) := by
  let line : ℝ → CoreDisplacement r × (Fin 2 → ℝ) := fun t ↦
    (0, t • Pi.single g 1)
  have hlineDeriv : HasDerivAt line (0, Pi.single g 1) 0 := by
    have he : HasDerivAt
        (fun t : ℝ ↦ t • (Pi.single g 1 : Fin 2 → ℝ))
        (Pi.single g 1) 0 := by
      simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const
        (Pi.single g 1 : Fin 2 → ℝ)
    exact (hasDerivAt_const 0 (0 : CoreDisplacement r)).prodMk he
  have hchain := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlineDeriv
    (by
      change (0 : CoreDisplacement r × (Fin 2 → ℝ)) = line 0
      apply Prod.ext
      · rfl
      · funext k
        simp [line])
  have hexact :=
    hasDerivAt_twoRestartCurrentIntrinsicPhysicalReturn_externalNormal
      configuration.source configuration.phase_coprime hq hcoprimeAt ha g
        hPa hQa hxa hdetP hdetQ hdetRaw hsource hline.momentGram
        hline.monicZero hline.monicEnergy hline.rawMomentGram
        hline.firstMomentGram hline.firstMonicZero
  have heq : ((fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
      twoRestartNormalVectorCLM configuration.source
        (twoRestartCurrentParametricPhysicalReturn
          configuration (q, a) w)) ∘ line) =
      fun t ↦ twoRestartNormalVectorCLM configuration.source
        (twoRestartCurrentIntrinsicPhysicalReturn configuration.source
          configuration.phase_coprime q
            (twoRestartCurrentPhysicalExternalStateCurve
              configuration.source q a g t)) := by
    funext t
    rfl
  rw [heq] at hchain
  exact hchain.unique hexact

private theorem twoRestartCurrentExternalCoreResponse_basis_decomposition
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ) (e : Fin 2 → ℝ) :
    twoRestartCurrentExternalCoreResponse source qa e =
      e 0 • twoRestartCurrentExternalCoreResponse source qa
          (Pi.single 0 1) +
        e 1 • twoRestartCurrentExternalCoreResponse source qa
          (Pi.single 1 1) := by
  classical
  let input : (Fin 2 → ℝ) →
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun e ↦
    ((0, ∑ g : Fin 2, scalarHopfNormalCoeff source.P source.Q
      source.germ.externalRoot qa.1 qa.2 g * e g),
      ((fun j ↦ ∑ g : Fin 2,
        source.germ.tangent qa.1 qa.2 g j * e g), 0))
  have hinput : input e =
      e 0 • input (Pi.single 0 1) + e 1 • input (Pi.single 1 1) := by
    dsimp only [input]
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [Fin.sum_univ_two]
        ring
    · apply Prod.ext
      · funext j
        simp [Fin.sum_univ_two]
        ring
      · funext g
        fin_cases g <;> simp
  unfold twoRestartCurrentExternalCoreResponse
  change twoRestartNormalVectorCLM source
      (scalarHopfStateJoinCLM source.restart_ge_two (input e)) =
    e 0 • twoRestartNormalVectorCLM source
        (scalarHopfStateJoinCLM source.restart_ge_two (input (Pi.single 0 1))) +
      e 1 • twoRestartNormalVectorCLM source
        (scalarHopfStateJoinCLM source.restart_ge_two (input (Pi.single 1 1)))
  calc
    _ = twoRestartNormalVectorCLM source
        (scalarHopfStateJoinCLM source.restart_ge_two
          (e 0 • input (Pi.single 0 1) +
            e 1 • input (Pi.single 1 1))) := by rw [hinput]
    _ = twoRestartNormalVectorCLM source
        (e 0 • scalarHopfStateJoinCLM source.restart_ge_two
            (input (Pi.single 0 1)) +
          e 1 • scalarHopfStateJoinCLM source.restart_ge_two
            (input (Pi.single 1 1))) := by rw [map_add, map_smul, map_smul]
    _ = _ := by rw [map_add, map_smul, map_smul]

/-- Two basis columns determine the complete external fderiv column. -/
theorem twoRestartCurrentExternalColumn_of_single
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (qa : ℝ × ℝ)
    (L : (CoreDisplacement r × (Fin 2 → ℝ)) →L[ℝ] CoreDisplacement r)
    (hbasis : ∀ g : Fin 2,
      L (0, Pi.single g 1) =
        twoRestartCurrentExternalCoreResponse source qa
          (Pi.single g 1)) :
    ∀ e : Fin 2 → ℝ, L (0, e) =
      twoRestartCurrentExternalCoreResponse source qa e := by
  intro e
  have he : e = e 0 • (Pi.single 0 1 : Fin 2 → ℝ) +
      e 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
    funext g
    fin_cases g <;> simp
  have hp : ((0 : CoreDisplacement r), e) =
      e 0 • ((0 : CoreDisplacement r), (Pi.single 0 1 : Fin 2 → ℝ)) +
        e 1 • ((0 : CoreDisplacement r), (Pi.single 1 1 : Fin 2 → ℝ)) := by
    apply Prod.ext
    · simp
    · funext g
      fin_cases g <;> simp
  rw [hp, map_add, map_smul, map_smul, hbasis 0, hbasis 1]
  exact (twoRestartCurrentExternalCoreResponse_basis_decomposition
    source qa e).symm

set_option maxHeartbeats 12000000 in
/-- On one moving-parameter collar, the normal projection of the physical return has exactly the complete named source external column. -/
theorem twoRestartCurrentParametricPhysicalReturn_externalColumn_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ e : Fin 2 → ℝ,
        (fderiv ℝ
          (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
            twoRestartNormalVectorCLM configuration.source
              (twoRestartCurrentParametricPhysicalReturn
                configuration qa w)) 0) (0, e) =
          twoRestartCurrentExternalCoreResponse
            configuration.source qa e := by
  let source := configuration.source
  let hcoprime := configuration.phase_coprime
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  let cbase : ℝ × ℝ → TwoRestartPhaseCoefficientState r :=
    fun qa ↦ twoRestartPhaseCoefficientBase source qa.1 qa.2
  let qcbase : ℝ × ℝ → TwoRestartParameterCoefficientState r :=
    fun qa ↦ (qa.1, cbase qa)
  have hcbase : AnalyticAt ℝ cbase p := by
    have ha : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.2) p := analyticAt_snd
    have hc : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ fun j : Fin r ↦
          (source.P qa.1).coeff (j : ℕ)) p := by
      apply AnalyticAt.pi
      intro j
      change AnalyticAt ℝ
        ((fun q ↦ (source.P q).coeff (j : ℕ)) ∘ Prod.fst) p
      exact (source.P_coeff_analyticAt (j : ℕ)).comp
        (f := fun qa : ℝ × ℝ ↦ qa.1) analyticAt_fst
    simpa only [cbase, twoRestartPhaseCoefficientBase] using ha.prod hc
  have hqcbase : AnalyticAt ℝ qcbase p := analyticAt_fst.prod hcbase
  have hqcbase_tendsto : Tendsto qcbase (nhds p)
      (nhds (source.parameter,
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter))) := by
    have hzero : qcbase p =
        (source.parameter,
          twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter)) := by rfl
    simpa only [hzero] using hqcbase.continuousAt.tendsto
  have hdetP₀ :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0 := by
    simpa only [twoRestartPhasePWeight,
      twoRestartPhaseCoefficientChartToWeight_base source
        source.parameter_mem (source.germ.recovery source.parameter)] using
      twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source
  have hdetQ₀ :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0 :=
    twoRestartPhasePartner_base_det_ne_zero source
  have eregular : ∀ᶠ qa in nhds p,
      TwoRestartPhaseTwoStepRegularData source qa.1 (cbase qa) := by
    have hjoint :=
      twoRestartPhaseTwoStepRegularData_eventually_joint_base source
        configuration.P_eval_zero_ne configuration.Q_eval_zero_ne
        hdetP₀ hdetQ₀
    simpa only [qcbase] using hqcbase_tendsto.eventually hjoint
  have esource : ∀ᶠ qa in nhds p,
      (qa.1, cbase qa) ∈
        (twoRestartPhaseCoordinateJointHomeomorph
          source hcoprime).source := by
    have hopen :=
      (twoRestartPhaseCoordinateJointHomeomorph source hcoprime
        ).open_source.mem_nhds
          (twoRestartPhaseCoordinateJointBase_mem_source
            source hcoprime)
    change ∀ᶠ qa in nhds p, qcbase qa ∈
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).source
    exact hqcbase_tendsto.eventually hopen
  have ecoprime : ∀ᶠ qa in nhds p,
      IsCoprime (source.P qa.1) (source.Q qa.1) := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.1) (nhds p)
        (nhds source.parameter) := by
      simpa only [p] using
        (continuousAt_fst : ContinuousAt (fun qa : ℝ × ℝ ↦ qa.1) p).tendsto
    exact ht.eventually (source.eventually_coprime hcoprime)
  have edomain : ∀ᶠ qa in nhds p, qa.1 ∈ source.parameterDomain :=
    continuousAt_fst.tendsto.eventually source.parameterDomain_mem_nhds
  have erecovery : ∀ᶠ qa in nhds p, qa.2 ∈ source.recoveryDomain := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.2) (nhds p)
        (nhds (source.germ.recovery source.parameter)) := by
      simpa only [p] using
        (continuousAt_snd : ContinuousAt (fun qa : ℝ × ℝ ↦ qa.2) p).tendsto
    exact ht.eventually source.recoveryDomain_mem_nhds
  have ePa : ∀ᶠ qa in nhds p, (source.P qa.1).eval qa.2 ≠ 0 := by
    have h := (source.evalP_analyticAt
      (source.germ.recovery source.parameter)).continuousAt.eventually_ne
        source.P_recovery_ne
    simpa only [p, parameterizedPolynomialEval] using h
  have eQa : ∀ᶠ qa in nhds p, (source.Q qa.1).eval qa.2 ≠ 0 := by
    have h := (source.evalQ_analyticAt
      (source.germ.recovery source.parameter)).continuousAt.eventually_ne
        source.Q_recovery_ne
    simpa only [p, parameterizedPolynomialEval] using h
  have hrootBase (i : Fin (r + 2)) :
      source.germ.coreRoot source.parameter i ≠
        source.germ.recovery source.parameter := by
    intro heq
    have hp := source.phaseP_pos i
    rw [scalarHopfPhaseWeightP, heq, sub_self, zero_mul, zero_div] at hp
    exact lt_irrefl 0 hp
  have eroot : ∀ᶠ qa in nhds p,
      ∀ i : Fin (r + 2), source.germ.coreRoot qa.1 i ≠ qa.2 := by
    rw [eventually_all]
    intro i
    have hfun : AnalyticAt ℝ
        (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i - qa.2) p := by
      have hr : AnalyticAt ℝ
          (fun qa : ℝ × ℝ ↦ source.germ.coreRoot qa.1 i) p := by
        change AnalyticAt ℝ
          ((fun q ↦ source.germ.coreRoot q i) ∘ Prod.fst) p
        exact (source.coreRoot_analyticAt i).comp
          (f := fun qa : ℝ × ℝ ↦ qa.1) analyticAt_fst
      exact hr.sub analyticAt_snd
    have hne : source.germ.coreRoot p.1 i - p.2 ≠ 0 :=
      sub_ne_zero.mpr (hrootBase i)
    filter_upwards [hfun.continuousAt.eventually_ne hne] with qa hqa
    exact sub_ne_zero.mp hqa
  have hreturnJoint :=
    twoRestartCurrentParametricPhysicalReturn_joint_analyticAt
      configuration
  have htend : Tendsto (fun qa : ℝ × ℝ ↦
      ((qa, 0) : (ℝ × ℝ) ×
        (CoreDisplacement r × (Fin 2 → ℝ)))) (nhds p)
      (nhds ((p, 0) : (ℝ × ℝ) ×
        (CoreDisplacement r × (Fin 2 → ℝ)))) := by
    change ContinuousAt (fun qa : ℝ × ℝ ↦
      ((qa, 0) : (ℝ × ℝ) ×
        (CoreDisplacement r × (Fin 2 → ℝ)))) p
    fun_prop
  have hreturn : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ
        (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
          twoRestartNormalVectorCLM source
            (twoRestartCurrentParametricPhysicalReturn
              configuration qa w)) 0 := by
    have hproj : AnalyticAt ℝ
        (fun qaw : (ℝ × ℝ) ×
            (CoreDisplacement r × (Fin 2 → ℝ)) ↦
          twoRestartNormalVectorCLM source
            (twoRestartCurrentParametricPhysicalReturn
              configuration qaw.1 qaw.2)) (p, 0) :=
      ((twoRestartNormalVectorCLM source).analyticAt _).comp hreturnJoint
    have hslice (qa : ℝ × ℝ) : AnalyticAt ℝ
        (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦ (qa, w)) 0 :=
      analyticAt_const.prod analyticAt_id
    filter_upwards [htend.eventually hproj.eventually_analyticAt] with qa hqa
    exact hqa.comp (hslice qa)
  filter_upwards [eregular, esource, ecoprime, edomain, erecovery, ePa, eQa,
    eroot, hreturn] with qa hregular hsource hcoprimeAt hq ha hPa hQa hxa
      hreturnAt
  have hdetP :
      (finiteMomentGram r (source.germ.coreRoot qa.1)
        (twoRestartPhasePWeight source qa.1 qa.2)).det ≠ 0 := by
    simpa only [cbase, twoRestartPhasePWeight,
      twoRestartPhaseCoefficientChartToWeight_base source hq qa.2] using
      hregular.incoming_weight_det_ne
  have hdetQ :
      (finiteMomentGram r (source.germ.coreRoot qa.1)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot qa.1 qa.2)).det
        ≠ 0 := by
    have ht := hregular.partner_raw_det_ne
    have hincoming : generalMonicPolynomial r (cbase qa).2 =
        source.P qa.1 := by
      simpa only [cbase, twoRestartPhaseIncomingPolynomial] using
        twoRestartPhaseCoefficientBase_incoming source hq qa.2
    rw [hincoming] at ht
    change (finiteMomentGram r (source.germ.coreRoot qa.1)
      (twoRestartPhasePartnerRawWeight source qa.1 qa.2
        (source.P qa.1))).det ≠ 0 at ht
    rw [twoRestartPhasePartnerRawWeight_P_eq_phaseQ
      source hq qa.2] at ht
    exact ht
  have hincoming : generalMonicPolynomial r (cbase qa).2 = source.P qa.1 := by
    simpa only [cbase, twoRestartPhaseIncomingPolynomial] using
      twoRestartPhaseCoefficientBase_incoming source hq qa.2
  have hPzero : (source.P qa.1).eval 0 ≠ 0 := by
    rw [← hincoming]
    exact hregular.incoming_zero_ne
  have hpartner : twoRestartPhasePartnerPolynomial source qa.1
      (cbase qa).1 (generalMonicPolynomial r (cbase qa).2) =
        source.Q qa.1 := by
    rw [hincoming]
    simpa only [cbase, twoRestartPhaseCoefficientBase] using
      twoRestartPhasePartnerPolynomial_P_eq_Q source hq qa.2 hdetQ
  have hQzero : (source.Q qa.1).eval 0 ≠ 0 := by
    rw [← hpartner]
    exact hregular.partner_zero_ne
  have hdetQFull :
      (finiteMomentGram r (source.uncastSpectrumAt qa.1)
        (source.coreFaceWeight
          (scalarHopfPhaseWeightQ source.P source.germ.coreRoot qa.1 qa.2)
        )).det ≠ 0 := by
    change (finiteMomentGram r
      (Fin.append (source.germ.coreRoot qa.1) (source.germ.externalRoot qa.1))
      (appendZeroWeight 2
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot qa.1 qa.2))).det
          ≠ 0
    rw [finiteMomentGram_appendZeroWeight]
    exact hdetQ
  have hdetRaw :
      (finiteMomentGram r (source.uncastSpectrumAt qa.1)
        (twoRestartUnnormalizedNextWeight r
          (source.uncastSpectrumAt qa.1)
          (twoRestartExternalBaseWeight source qa.1 qa.2))).det ≠ 0 := by
    rw [twoRestartUnnormalizedNextWeight_externalBaseWeight
      source hq qa.2 hdetP]
    exact twoRestart_finiteMomentGram_const_mul_det_ne_zero
      source.C0_pos.ne' hdetQFull
  have hbasis : ∀ g : Fin 2,
      (fderiv ℝ
        (fun w : CoreDisplacement r × (Fin 2 → ℝ) ↦
          twoRestartNormalVectorCLM source
            (twoRestartCurrentParametricPhysicalReturn
              configuration qa w)) 0) (0, Pi.single g 1) =
        twoRestartCurrentExternalCoreResponse source qa
          (Pi.single g 1) := by
    intro g
    have hline := twoRestartExternalLineRegularity_of_fixedSheet
      source hq g hPzero hQzero hdetP hdetQ hdetRaw
    exact fderiv_twoRestartCurrentParametricPhysicalReturn_externalNormal_single
      configuration hq hcoprimeAt ha g hPa hQa hxa hdetP hdetQ hdetRaw
        hsource hline hreturnAt.differentiableAt
  exact twoRestartCurrentExternalColumn_of_single source qa _ hbasis

/-! ## External output column from the analytic multiplier -/

/-- At any regular moving fixed sheet where the multiplier is one,
the physical external output has the identity basis column. The derivative
of the multiplier itself cancels because the incoming external mass
vanishes at the base point. -/
theorem hasDerivAt_twoRestartCurrentIntrinsicPhysicalReturn_externalCoord
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q a : ℝ} {g k : Fin 2}
    (hone : twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q
          (twoRestartCurrentFixedSheetState source q a) k = 1)
    (hdiff : DifferentiableAt ℝ
      (fun z ↦ twoRestartCurrentPhysicalExternalMultiplier
        source hcoprime q z k)
      (twoRestartCurrentFixedSheetState source q a)) :
    HasDerivAt
      (fun t ↦ scalarHopfStatePhi
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q
          (twoRestartCurrentPhysicalExternalStateCurve
            source q a g t)) k)
      (if k = g then 1 else 0) 0 := by
  let fixed := twoRestartCurrentFixedSheetState source q a
  let direction := scalarHopfStateJoin source.restart_ge_two 0 0 0
    (Pi.single g 1)
  let curve := twoRestartCurrentPhysicalExternalStateCurve
    source q a g
  let multiplier : State r → ℝ := fun z ↦
    twoRestartCurrentPhysicalExternalMultiplier
      source hcoprime q z k
  have hcurve : HasDerivAt curve direction 0 := by
    simpa only [curve, direction] using
      hasDerivAt_twoRestartCurrentPhysicalExternalStateCurve
        source q a g
  have hcurveZero : curve 0 = fixed := by
    simp [curve, fixed]
  have hmass : HasDerivAt (fun t ↦ scalarHopfStatePhi (curve t) k)
      (if k = g then 1 else 0) 0 := by
    have heq : (fun t ↦ scalarHopfStatePhi (curve t) k) =
        fun t ↦ t * (if k = g then 1 else 0) := by
      funext t
      fin_cases g <;> fin_cases k <;>
        simp [curve, twoRestartCurrentPhysicalExternalStateCurve,
          twoRestartCurrentParametricPhysicalState]
    rw [heq]
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const
      (if k = g then 1 else 0)
  have hmultiplier : HasDerivAt (fun t ↦ multiplier (curve t))
      ((fderiv ℝ multiplier fixed) direction) 0 := by
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hcurveZero.symm
  have hproduct := hmass.mul hmultiplier
  have heq :
      (fun t ↦ scalarHopfStatePhi
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q
          (curve t)) k) =
      fun t ↦ scalarHopfStatePhi (curve t) k * multiplier (curve t) := by
    funext t
    exact twoRestartCurrentIntrinsicPhysicalReturn_external_factor
      source hcoprime q (curve t) k
  rw [heq]
  apply hproduct.congr_deriv
  rw [hcurveZero]
  have hmone : multiplier fixed = 1 := by
    simpa only [multiplier, fixed] using hone
  have hphizero : scalarHopfStatePhi fixed k = 0 := by
    simp [fixed, twoRestartCurrentFixedSheetState]
  rw [hmone, hphizero]
  ring

/-- Chain-rule transport through the raw-factor decoder when both the factor
state and the two external masses vary. -/
theorem hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp_external
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ)
    {curve : ℝ → TwoRestartPhaseFactorState r}
    {external : ℝ → Fin 2 → ℝ}
    {y d : TwoRestartPhaseFactorState r} {e : Fin 2 → ℝ}
    (hcurve : HasDerivAt curve d 0) (hcurve0 : curve 0 = y)
    (hexternal : HasDerivAt external e 0) :
    HasDerivAt
      (fun s ↦ twoRestartCurrentRawPhaseToScalar
        source q (curve s) (external s))
      (scalarHopfStateJoin source.restart_ge_two d.1
        (d.2 (twoRestartNormalUIndex source.restart_ge_two))
        (fun j ↦ d.2
          (twoRestartNormalBIndex source.restart_ge_two j)) e) 0 := by
  let core : ℝ → State r := fun s ↦
    twoRestartCurrentRawPhaseToScalar source q (curve s) 0
  let ext : ℝ → State r := fun s ↦
    scalarHopfStateJoin source.restart_ge_two 0 0 0 (external s)
  have hcore : HasDerivAt core
      (twoRestartCurrentRawPhaseDirectionToScalar source d) 0 := by
    simpa only [core] using
      hasDerivAt_twoRestartCurrentRawPhaseToScalar_comp
        source q hcurve hcurve0
  have hext : HasDerivAt ext
      (scalarHopfStateJoin source.restart_ge_two 0 0 0 e) 0 := by
    let inject : (Fin 2 → ℝ) →L[ℝ] State r :=
      (scalarHopfStateJoinCLM source.restart_ge_two).comp
        ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) |>.prod
            ((0 : (Fin 2 → ℝ) →L[ℝ] (Fin (r - 1) → ℝ)).prod
              (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))))
    change HasDerivAt (inject ∘ external) (inject e) 0
    exact inject.hasFDerivAt.comp_hasDerivAt 0 hexternal
  have hsum := hcore.add hext
  have heq : (fun s ↦ twoRestartCurrentRawPhaseToScalar
      source q (curve s) (external s)) = fun s ↦ core s + ext s := by
    funext s
    simpa only [core, ext, twoRestartCurrentRawPhaseToScalar] using
      scalarHopfStateJoin_split_external source.restart_ge_two
        (curve s).1
        ((curve s).2 (twoRestartNormalUIndex source.restart_ge_two) -
          (twoRestartPhaseIntrinsicBase source q (curve s).1).2
            (twoRestartNormalUIndex source.restart_ge_two) +
          twoRestartNormalVector source.restart_ge_two
            (source.germ.equilibrium source.restart_ge_two q)
              (twoRestartNormalUIndex source.restart_ge_two))
        (fun j ↦
          (curve s).2 (twoRestartNormalBIndex source.restart_ge_two j) -
            (twoRestartPhaseIntrinsicBase source q (curve s).1).2
              (twoRestartNormalBIndex source.restart_ge_two j) +
            twoRestartNormalVector source.restart_ge_two
              (source.germ.equilibrium source.restart_ge_two q)
                (twoRestartNormalBIndex source.restart_ge_two j))
        (external s)
  rw [heq]
  apply hsum.congr_deriv
  exact (scalarHopfStateJoin_split_external source.restart_ge_two d.1
    (d.2 (twoRestartNormalUIndex source.restart_ge_two))
    (fun j ↦ d.2 (twoRestartNormalBIndex source.restart_ge_two j))
    e).symm

end

end ProofProject
