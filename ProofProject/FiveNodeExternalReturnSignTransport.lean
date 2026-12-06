module

public import ProofProject.FiveNodeExternalFiniteMassQuantitativeTube

@[expose] public section


/-!
# Positive-rescaling sign transport for the five-node external return

The finite-external chart uses an unnormalized returned core, whereas the
completion orbit uses normalized face weights.  This module isolates the
exact positive common scales and transports the canonical regular-normal
sign through them.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- On a positive regular five-node weight, the canonical regular normal is
the reciprocal moment normal at the recovered pivot. -/
theorem fiveNodeCanonicalRegularNormal_eq_momentNormal
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0) :
    fiveNodeCanonicalRegularNormal lam w =
      fiveNodeMomentNormal lam w (fiveNodePivot lam w) := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5,
        w i * generalMonicEval 3
          (generalMonicCoefficients 3 lam w) (lam i) *
            lam i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 lam w hdet
  have hH : 0 < generalMonicEnergy 3 lam w
      (generalMonicCoefficients 3 lam w) := by
    simpa [threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using
      fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  symm
  simpa [fiveNodeCanonicalRegularNormal] using
    fiveNodeMomentNormal_eq_regularNormal
      hlam hw horth hH (by simpa [threeStepWeightEval] using heval)

/-- With zero external mass, the finite-external returned core is the ordinary unnormalized two-block returned shape. -/
theorem fiveNodeExternalReturnedCoreShape_zero_eq_unnormalizedReturnShape
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    fiveNodeExternalReturnedCoreShape lam eta w 0 =
      threeStepUnnormalizedReturnShape lam w := by
  funext i
  unfold fiveNodeExternalReturnedCoreShape fiveNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  simp only [fiveNodeExternalAmbientWeight_zero_inl,
    fiveNodeExternalAmbientSpectrum]
  rw [threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero,
    threeStepWeightPolynomial_raw_fiveNodeExternalAmbientWeight_zero]

/-- The ordinary unnormalized two-block returned shape differs from the
normalized exact return by the product of the two positive block energies. -/
theorem threeStepUnnormalizedReturnShape_eq_energy_mul_return
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w : ι → ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetMap : (finiteMomentGram 3 lam
      (threeStepWeightMap lam w)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hJ : threeStepWeightEnergy lam
      (threeStepWeightMap lam w) ≠ 0) :
    threeStepUnnormalizedReturnShape lam w = fun i ↦
      (threeStepWeightEnergy lam w *
          threeStepWeightEnergy lam (threeStepWeightMap lam w)) *
        threeStepWeightReturn lam w i := by
  let H := threeStepWeightEnergy lam w
  let u := threeStepWeightMap lam w
  let raw := threeStepUnnormalizedNextWeight lam w
  have hraw : raw = fun i ↦ H * u i := by
    funext i
    dsimp [raw, H, u, threeStepUnnormalizedNextWeight,
      threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval]
    field_simp [hH]
  have hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ H * u i)).det ≠ 0 := by
    rw [← hraw]
    exact hdetRaw
  have hQ : threeStepWeightPolynomial lam raw =
      threeStepWeightPolynomial lam u := by
    rw [hraw]
    exact threeStepWeightPolynomial_const_mul
      hH hdetMap hdetScaled
  funext i
  have hreturn : threeStepWeightReturn lam w i =
      u i * (threeStepWeightPolynomial lam u).eval (lam i) ^ 2 /
        threeStepWeightEnergy lam u := by
    simp only [threeStepWeightReturn, threeStepWeightMap,
      threeStepWeightPolynomial_eval, u]
  unfold threeStepUnnormalizedReturnShape
  change w i *
      ((threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam raw).eval (lam i)) ^ 2 =
    H * threeStepWeightEnergy lam u * threeStepWeightReturn lam w i
  rw [hreturn, hQ]
  have hu : u i = w i *
      (threeStepWeightPolynomial lam w).eval (lam i) ^ 2 / H := by
    dsimp [u, H, threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval]
  rw [hu]
  have hH' : H ≠ 0 := by simpa [H] using hH
  have hJ' : threeStepWeightEnergy lam u ≠ 0 := by
    simpa [u] using hJ
  field_simp [hH', hJ']

/-- Consequently the zero-mass rescaled external core is a displayed common
multiple of the normalized exact five-node return. -/
theorem fiveNodeExternalReturnedCoreRescaled_zero_eq_mul_return
    {lam w : Fin 5 → ℝ} (eta : κ → ℝ) {C0 : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetMap : (finiteMomentGram 3 lam
      (threeStepWeightMap lam w)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hJ : threeStepWeightEnergy lam
      (threeStepWeightMap lam w) ≠ 0) :
    fiveNodeExternalReturnedCoreRescaled lam eta w C0 0 = fun i ↦
      ((C0 ^ 2)⁻¹ *
        (threeStepWeightEnergy lam w *
          threeStepWeightEnergy lam (threeStepWeightMap lam w))) *
        threeStepWeightReturn lam w i := by
  rw [show fiveNodeExternalReturnedCoreRescaled lam eta w C0 0 =
      fun i ↦ (C0 ^ 2)⁻¹ *
        fiveNodeExternalReturnedCoreShape lam eta w 0 i by rfl]
  rw [fiveNodeExternalReturnedCoreShape_zero_eq_unnormalizedReturnShape]
  rw [threeStepUnnormalizedReturnShape_eq_energy_mul_return
    hH hdetMap hdetRaw hJ]
  funext i
  ring

/-- A positive common scaling transports both weak orientations of the
canonical regular normal. -/
theorem fiveNodeCanonicalRegularNormal_const_mul_weak_sign
    {lam w : Fin 5 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ c * w i)).det ≠ 0) :
    (0 ≤ fiveNodeCanonicalRegularNormal lam w →
      0 ≤ fiveNodeCanonicalRegularNormal lam (fun i ↦ c * w i)) ∧
    (fiveNodeCanonicalRegularNormal lam w ≤ 0 →
      fiveNodeCanonicalRegularNormal lam (fun i ↦ c * w i) ≤ 0) := by
  rw [fiveNodeCanonicalRegularNormal_const_mul
    hc.ne' hdet hdetScaled]
  exact ⟨fun h ↦ mul_nonneg hc.le h,
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩

/-- Weak-sign form of the exact five-node normal-return estimate, including
the zero case. -/
theorem fiveNode_normalReturn_weak_sign
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hsum : ∑ i : Fin 5, w i = 1)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapPlus : ∀ i, lam i - fiveNodePivot lam wplus ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    (0 ≤ fiveNodeMomentNormal lam w (fiveNodePivot lam w) →
      0 ≤ fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)) ∧
    (fiveNodeMomentNormal lam w (fiveNodePivot lam w) ≤ 0 →
      fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) ≤ 0) := by
  let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
  let Aplus := fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus)
  have hstrict := fiveNode_normalReturn_strict_sign
    hlam hw hwplus hsum hgap hgapPlus hreturn hsmall
  have hzero (hA : A = 0) : Aplus = 0 := by
    have hdelta : fiveNodePivotDisplacement lam w = 0 := by
      simp [fiveNodePivotDisplacement, A, hA]
    have hnormalization : fiveNodeReturnNormalization lam w = 1 := by
      simp [fiveNodeReturnNormalization, A, hA]
    have hwEq : wplus = w := by
      funext i
      rw [hreturn i, hdelta, hnormalization]
      simp
    simp [Aplus, A, hwEq, hA]
  constructor
  · intro hA
    rcases hA.eq_or_lt with hzeroA | hposA
    · exact le_of_eq (hzero (by simpa [A] using hzeroA.symm)).symm
    · exact (hstrict.1 (by simpa [A] using hposA)).le
  · intro hA
    rcases hA.eq_or_lt with hzeroA | hnegA
    · exact le_of_eq (hzero (by simpa [A] using hzeroA))
    · exact (hstrict.2 (by simpa [A] using hnegA)).le

/-- The unforced zero-external-mass chart preserves both weak orientations
of the incoming reciprocal moment normal.  This closes the algebraic `hbase`
premise of the sequence barrier on the usual small five-node chart. -/
theorem fiveNodeExternalReturnedRescaledRegularNormal_zero_weak_sign
    {lam w : Fin 5 → ℝ} (eta : κ → ℝ) {C0 : ℝ}
    (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 5, w i = 1)
    (hC0 : C0 ≠ 0)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (hevalReturn : ∀ i,
      threeStepWeightEval lam (threeStepWeightReturn lam w) (lam i) ≠ 0)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hgapReturn : ∀ i,
      lam i - fiveNodePivot lam (threeStepWeightReturn lam w) ≠ 0)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    (0 ≤ fiveNodeMomentNormal lam w (fiveNodePivot lam w) →
      0 ≤ fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 0) ∧
    (fiveNodeMomentNormal lam w (fiveNodePivot lam w) ≤ 0 →
      fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 0 ≤ 0) := by
  let H := threeStepWeightEnergy lam w
  let u := threeStepWeightMap lam w
  let J := threeStepWeightEnergy lam u
  let wplus := threeStepWeightReturn lam w
  let c := (C0 ^ 2)⁻¹ * (H * J)
  have hHpos : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have huPos (i : Fin 5) : 0 < u i := by
    exact threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hJpos : 0 < J := by
    simpa [J, u] using
      fiveNode_threeStepWeightEnergy_pos_of_positive hlam huPos
  have hdetMap : (finiteMomentGram 3 lam u).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam huPos
  have hrawPos (i : Fin 5) :
      0 < threeStepUnnormalizedNextWeight lam w i := by
    unfold threeStepUnnormalizedNextWeight
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa only [threeStepWeightPolynomial_eval] using heval i))
  have hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hrawPos
  have hreturn (i : Fin 5) : wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w := by
    simpa [wplus] using
      fiveNode_threeStepWeightReturn_profile hlam hw hsum heval i
  have hNpos : 0 < fiveNodeReturnNormalization lam w :=
    fiveNode_threeStepWeightReturn_normalization_pos
      hlam hw hsum heval
  have hwplusPos (i : Fin 5) : 0 < wplus i := by
    rw [hreturn i]
    apply div_pos
    · apply mul_pos (hw i)
      apply sq_pos_of_pos
      have hrUpper := (le_abs_self
        (fiveNodePivotDisplacement lam w /
          (lam i - fiveNodePivot lam w))).trans (hsmall i)
      norm_num at hrUpper ⊢
      linarith
    · exact hNpos
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hC0))
      (mul_pos hHpos hJpos)
  have hcore :
      fiveNodeExternalReturnedCoreRescaled lam eta w C0 0 =
        fun i ↦ c * wplus i := by
    simpa [c, H, J, u, wplus] using
      fiveNodeExternalReturnedCoreRescaled_zero_eq_mul_return
        eta hHpos.ne' hdetMap hdetRaw hJpos.ne'
  have hdetPlus : (finiteMomentGram 3 lam wplus).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hwplusPos
  have hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ c * wplus i)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam
      (fun i ↦ mul_pos hc (hwplusPos i))
  have hfscale :
      fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0 0 =
        c * fiveNodeCanonicalRegularNormal lam wplus := by
    unfold fiveNodeExternalReturnedRescaledRegularNormal
    rw [hcore]
    exact fiveNodeCanonicalRegularNormal_const_mul
      hc.ne' hdetPlus hdetScaled
  have hweak := fiveNode_normalReturn_weak_sign
    hlam hw hwplusPos hsum hgap
      (by simpa [wplus] using hgapReturn) hreturn hsmall
  have hcanonPlus : fiveNodeCanonicalRegularNormal lam wplus =
      fiveNodeMomentNormal lam wplus (fiveNodePivot lam wplus) :=
    fiveNodeCanonicalRegularNormal_eq_momentNormal
      hlam hwplusPos (by
        simpa only [threeStepWeightPolynomial_eval, wplus] using hevalReturn)
  constructor
  · intro hA
    rw [hfscale, hcanonPlus]
    exact mul_nonneg hc.le (hweak.1 hA)
  · intro hA
    rw [hfscale, hcanonPlus]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hweak.2 hA)

/-- If a returned rescaled core is a positive common multiple of a positive
normalized target weight, its regular-normal sign is exactly transported to
that target.  This is the algebraic `hnext` adapter used by the orbit theorem. -/
theorem fiveNodeExternalReturnedRescaledRegularNormal_sign_transport_of_eq_pos_mul
    {lam : Fin 5 → ℝ} (eta : κ → ℝ) {w : Fin 5 → ℝ} {C0 : ℝ}
    {E : κ → ℝ} {wplus : Fin 5 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hscale : fiveNodeExternalReturnedCoreRescaled lam eta w C0 E =
      fun i ↦ c * wplus i)
    (hdetPlus : (finiteMomentGram 3 lam wplus).det ≠ 0)
    (hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ c * wplus i)).det ≠ 0) :
    (0 ≤ fiveNodeCanonicalRegularNormal lam wplus →
      0 ≤ fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 E) ∧
    (fiveNodeCanonicalRegularNormal lam wplus ≤ 0 →
      fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 E ≤ 0) := by
  unfold fiveNodeExternalReturnedRescaledRegularNormal
  rw [hscale]
  exact fiveNodeCanonicalRegularNormal_const_mul_weak_sign
    hc hdetPlus hdetScaled

/-- Exact weak-sign equivalence under a positive common returned-core
rescaling.  The reverse implications are the `hnext` transport needed by
the orbit barrier: a sign established for the unnormalized returned core is
the same sign for the next normalized face weight. -/
theorem fiveNodeExternalReturnedRescaledRegularNormal_sign_iff_of_eq_pos_mul
    {lam : Fin 5 → ℝ} (eta : κ → ℝ) {w : Fin 5 → ℝ} {C0 : ℝ}
    {E : κ → ℝ} {wplus : Fin 5 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hscale : fiveNodeExternalReturnedCoreRescaled lam eta w C0 E =
      fun i ↦ c * wplus i)
    (hdetPlus : (finiteMomentGram 3 lam wplus).det ≠ 0)
    (hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ c * wplus i)).det ≠ 0) :
    (0 ≤ fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 E ↔
      0 ≤ fiveNodeCanonicalRegularNormal lam wplus) ∧
    (fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 E ≤ 0 ↔
      fiveNodeCanonicalRegularNormal lam wplus ≤ 0) := by
  have heq :
      fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0 E =
        c * fiveNodeCanonicalRegularNormal lam wplus := by
    unfold fiveNodeExternalReturnedRescaledRegularNormal
    rw [hscale]
    exact fiveNodeCanonicalRegularNormal_const_mul
      hc.ne' hdetPlus hdetScaled
  rw [heq]
  constructor
  · exact mul_nonneg_iff_of_pos_left hc
  · constructor
    · exact fun h ↦ nonpos_of_mul_nonpos_left (by
        simpa [mul_comm] using h) hc
    · exact fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h

end

end ProofProject
