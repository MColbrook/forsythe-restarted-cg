module

public import ProofProject.FourNodeRetraction

@[expose] public section


/-!
# Exact four-node return in squared-weight coordinates

The exact two-block return has a transported scalar defect and a
single oriented drift coefficient.  The perturbative proof compares
its retracted pseudo-orbit with these two scalar identities.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fourNodeWeightDefect (lam : ι → ℝ) (S : Finset ι) (w : ι → ℝ) : ℝ :=
  (twoMonicPolynomial lam w *
      twoMonicPolynomial lam (twoStepWeightMap lam w) -
    fourNodeNodal lam S).coeff 3

def fourNodeWeightMultiplier (lam : ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) : ℝ :=
  fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
      (twoStepWeightMap lam w) /
    fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightMap lam w))
      (twoStepWeightMap lam w)

def fourNodeWeightReturnMultiplier (lam : ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) : ℝ :=
  fourNodeWeightMultiplier lam S (twoStepWeightMap lam w) *
    fourNodeWeightMultiplier lam S w

def fourNodeWeightDriftCoeff (lam : ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) : ℝ :=
  (fourNodeNodal lam S).eval (fourNodeAlpha lam S w) /
    twoMonicEnergy lam (twoStepWeightMap lam w)

def fourNodeWeightReturnDriftCoeff (lam : ι → ℝ) (S : Finset ι)
    (w : ι → ℝ) : ℝ :=
  fourNodeWeightDriftCoeff lam S w +
    fourNodeWeightMultiplier lam S w *
      fourNodeWeightDriftCoeff lam S (twoStepWeightMap lam w)

theorem fourNodeWeightMultiplier_sub_one
    (lam : ι → ℝ) (S : Finset ι) (w : ι → ℝ)
    (hL : fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightMap lam w))
      (twoStepWeightMap lam w) ≠ 0) :
    fourNodeWeightMultiplier lam S w - 1 =
      ((fourNodeAlpha lam S w -
          fourNodeAlpha lam S (twoStepWeightMap lam w)) *
        ((fourNodeNodal lam S).coeff 3 -
          twoMonicLinearCoeff lam (twoStepWeightMap lam w) +
          fourNodeAlpha lam S w +
          fourNodeAlpha lam S (twoStepWeightMap lam w))) /
        fourNodeTransportFactor lam S
          (fourNodeAlpha lam S (twoStepWeightMap lam w))
          (twoStepWeightMap lam w) := by
  rw [fourNodeWeightMultiplier, div_sub_one hL,
    fourNodeTransportFactor_sub]

/-- The one-block form of the four-node transport and drift identities.  It
is the minimal exact statement needed for the return-multiplier asymptotics;
the two-block theorem below is its iterated form. -/
theorem fourNodeWeight_exact_step
    {lam w : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hw : IsRegularTwoStepWeight lam w)
    (hw1 : IsRegularTwoStepWeight lam (twoStepWeightMap lam w))
    (hw2 : IsRegularTwoStepWeight lam (twoStepWeightReturn lam w))
    (hsupport : ∀ i ∉ S, w i = 0)
    (hL : fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightMap lam w))
      (twoStepWeightMap lam w) ≠ 0) :
    fourNodeWeightDefect lam S (twoStepWeightMap lam w) =
        fourNodeWeightMultiplier lam S w * fourNodeWeightDefect lam S w ∧
      fourNodeAlpha lam S (twoStepWeightMap lam w) -
          fourNodeAlpha lam S w =
        fourNodeWeightDriftCoeff lam S w * fourNodeWeightDefect lam S w := by
  let y0 := weightSqrt w
  let y1 := twoStepSignedMap lam y0
  let y2 := twoStepSignedMap lam y1
  have hb0 : IsTwoStepSpectralBlock lam y0 y1 := by
    simpa [y0, y1] using regularWeight_sqrt_block hw
  have wy0 : spectralWeight y0 = w := by
    simpa [y0] using spectralWeight_weightSqrt hw.1
  have wy1 : spectralWeight y1 = twoStepWeightMap lam w := by
    calc
      spectralWeight y1 = twoStepWeightMap lam (spectralWeight y0) :=
        spectralWeight_eq_twoStepWeightMap hb0
      _ = twoStepWeightMap lam w := by rw [wy0]
  have hb1 : IsTwoStepSpectralBlock lam y1 y2 := by
    apply isTwoStepSpectralBlock_signedMap
    · exact isTwoStepSpectralBlock_unit hb0
    · simpa [wy1] using hw1.2.2.1
    · simpa [wy1] using hw1.2.2.2.1
    · simpa [wy1] using hw1.2.2.2.2
  have wy2 : spectralWeight y2 = twoStepWeightReturn lam w := by
    calc
      spectralWeight y2 = twoStepWeightMap lam (spectralWeight y1) :=
        spectralWeight_eq_twoStepWeightMap hb1
      _ = twoStepWeightReturn lam w := by rw [wy1]; rfl
  have hs0 : ∀ i ∉ S, spectralWeight y0 i = 0 := by
    simpa [wy0] using hsupport
  have hs1 : ∀ i ∉ S, spectralWeight y1 i = 0 := by
    simpa [wy1] using twoStepWeightMap_supported (lam := lam) hsupport
  have hs2 : ∀ i ∉ S, spectralWeight y2 i = 0 := by
    simpa [wy2, twoStepWeightReturn] using
      twoStepWeightMap_supported (lam := lam)
        (twoStepWeightMap_supported (lam := lam) hsupport)
  have hdrift := fourNode_alpha_drift hlam hS hs0 hs1 hb0 hb1
  have htransport :=
    fourNode_sign_transport hlam hS hs0 hs1 hs2 hb0 hb1
      (by
        apply isTwoStepSpectralBlock_signedMap
        · exact isTwoStepSpectralBlock_unit hb1
        · simpa [wy2] using hw2.2.2.1
        · simpa [wy2] using hw2.2.2.2.1
        · simpa [wy2] using hw2.2.2.2.2)
  have hd :
      fourNodeAlpha lam S (twoStepWeightMap lam w) - fourNodeAlpha lam S w =
        fourNodeWeightDriftCoeff lam S w * fourNodeWeightDefect lam S w := by
    convert hdrift using 1 <;>
      simp [fourNodeWeightDriftCoeff, fourNodeWeightDefect,
        fourNodeDefectCoeff, fourNodeBlockPolynomial, wy0, wy1] <;> ring
  have ht :
      fourNodeWeightDefect lam S (twoStepWeightMap lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightMap lam w) =
        fourNodeWeightDefect lam S w *
          fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
            (twoStepWeightMap lam w) := by
    simpa [fourNodeWeightDefect, fourNodeDefectCoeff,
      fourNodeBlockPolynomial, twoStepWeightReturn, wy0, wy1, wy2]
      using htransport
  have hm : fourNodeWeightDefect lam S (twoStepWeightMap lam w) =
      fourNodeWeightMultiplier lam S w * fourNodeWeightDefect lam S w := by
    rw [fourNodeWeightMultiplier, div_mul_eq_mul_div]
    apply (eq_div_iff hL).2
    calc
      fourNodeWeightDefect lam S (twoStepWeightMap lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightMap lam w) =
        fourNodeWeightDefect lam S w *
          fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
            (twoStepWeightMap lam w) := ht
      _ = fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
            (twoStepWeightMap lam w) * fourNodeWeightDefect lam S w := by ring
  exact ⟨hm, hd⟩

theorem fourNodeWeight_exact_return
    {lam w : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hw : IsRegularTwoStepWeight lam w)
    (hw1 : IsRegularTwoStepWeight lam (twoStepWeightMap lam w))
    (hw2 : IsRegularTwoStepWeight lam (twoStepWeightReturn lam w))
    (hw3 : IsRegularTwoStepWeight lam
      (twoStepWeightMap lam (twoStepWeightReturn lam w)))
    (hsupport : ∀ i ∉ S, w i = 0)
    (hL1 : fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightMap lam w))
      (twoStepWeightMap lam w) ≠ 0)
    (hL2 : fourNodeTransportFactor lam S
      (fourNodeAlpha lam S (twoStepWeightReturn lam w))
      (twoStepWeightReturn lam w) ≠ 0) :
    fourNodeWeightDefect lam S (twoStepWeightReturn lam w) =
        fourNodeWeightReturnMultiplier lam S w *
          fourNodeWeightDefect lam S w ∧
      fourNodeAlpha lam S (twoStepWeightReturn lam w) -
          fourNodeAlpha lam S w =
        fourNodeWeightReturnDriftCoeff lam S w *
          fourNodeWeightDefect lam S w := by
  let y0 := weightSqrt w
  let y1 := twoStepSignedMap lam y0
  let y2 := twoStepSignedMap lam y1
  let y3 := twoStepSignedMap lam y2
  let y4 := twoStepSignedMap lam y3
  have hb0 : IsTwoStepSpectralBlock lam y0 y1 := by
    simpa [y0, y1] using regularWeight_sqrt_block hw
  have wy0 : spectralWeight y0 = w := by
    simpa [y0] using spectralWeight_weightSqrt hw.1
  have wy1 : spectralWeight y1 = twoStepWeightMap lam w := by
    calc
      spectralWeight y1 = twoStepWeightMap lam (spectralWeight y0) :=
        spectralWeight_eq_twoStepWeightMap hb0
      _ = twoStepWeightMap lam w := by rw [wy0]
  have hb1 : IsTwoStepSpectralBlock lam y1 y2 := by
    apply isTwoStepSpectralBlock_signedMap
    · exact isTwoStepSpectralBlock_unit hb0
    · simpa [wy1] using hw1.2.2.1
    · simpa [wy1] using hw1.2.2.2.1
    · simpa [wy1] using hw1.2.2.2.2
  have wy2 : spectralWeight y2 = twoStepWeightReturn lam w := by
    calc
      spectralWeight y2 = twoStepWeightMap lam (spectralWeight y1) :=
        spectralWeight_eq_twoStepWeightMap hb1
      _ = twoStepWeightReturn lam w := by rw [wy1]; rfl
  have hb2 : IsTwoStepSpectralBlock lam y2 y3 := by
    apply isTwoStepSpectralBlock_signedMap
    · exact isTwoStepSpectralBlock_unit hb1
    · simpa [wy2] using hw2.2.2.1
    · simpa [wy2] using hw2.2.2.2.1
    · simpa [wy2] using hw2.2.2.2.2
  have wy3 : spectralWeight y3 =
      twoStepWeightMap lam (twoStepWeightReturn lam w) := by
    calc
      spectralWeight y3 = twoStepWeightMap lam (spectralWeight y2) :=
        spectralWeight_eq_twoStepWeightMap hb2
      _ = twoStepWeightMap lam (twoStepWeightReturn lam w) := by rw [wy2]
  have hb3 : IsTwoStepSpectralBlock lam y3 y4 := by
    apply isTwoStepSpectralBlock_signedMap
    · exact isTwoStepSpectralBlock_unit hb2
    · simpa [wy3] using hw3.2.2.1
    · simpa [wy3] using hw3.2.2.2.1
    · simpa [wy3] using hw3.2.2.2.2
  have hs0 : ∀ i ∉ S, spectralWeight y0 i = 0 := by
    simpa [wy0] using hsupport
  have hs1 : ∀ i ∉ S, spectralWeight y1 i = 0 := by
    simpa [wy1] using twoStepWeightMap_supported (lam := lam) hsupport
  have hs2 : ∀ i ∉ S, spectralWeight y2 i = 0 := by
    simpa [wy2, twoStepWeightReturn] using
      twoStepWeightMap_supported (lam := lam)
        (twoStepWeightMap_supported (lam := lam) hsupport)
  have hs3 : ∀ i ∉ S, spectralWeight y3 i = 0 := by
    simpa [wy3, twoStepWeightReturn] using
      twoStepWeightMap_supported (lam := lam)
        (twoStepWeightMap_supported (lam := lam)
          (twoStepWeightMap_supported (lam := lam) hsupport))
  have hdrift0 := fourNode_alpha_drift hlam hS hs0 hs1 hb0 hb1
  have hdrift1 := fourNode_alpha_drift hlam hS hs1 hs2 hb1 hb2
  have htransport0 := fourNode_sign_transport hlam hS hs0 hs1 hs2 hb0 hb1 hb2
  have htransport1 := fourNode_sign_transport hlam hS hs1 hs2 hs3 hb1 hb2 hb3
  have hd0 :
      fourNodeAlpha lam S (twoStepWeightMap lam w) - fourNodeAlpha lam S w =
        fourNodeWeightDriftCoeff lam S w * fourNodeWeightDefect lam S w := by
    convert hdrift0 using 1 <;>
      simp [fourNodeWeightDriftCoeff, fourNodeWeightDefect,
        fourNodeDefectCoeff, fourNodeBlockPolynomial, wy0, wy1] <;> ring
  have hd1 :
      fourNodeAlpha lam S (twoStepWeightReturn lam w) -
          fourNodeAlpha lam S (twoStepWeightMap lam w) =
        fourNodeWeightDriftCoeff lam S (twoStepWeightMap lam w) *
          fourNodeWeightDefect lam S (twoStepWeightMap lam w) := by
    convert hdrift1 using 1 <;>
      simp [fourNodeWeightDriftCoeff, fourNodeWeightDefect,
        fourNodeDefectCoeff, fourNodeBlockPolynomial, twoStepWeightReturn,
        wy1, wy2] <;> ring
  have ht0 :
      fourNodeWeightDefect lam S (twoStepWeightMap lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightMap lam w) =
        fourNodeWeightDefect lam S w *
          fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
            (twoStepWeightMap lam w) := by
    simpa [fourNodeWeightDefect, fourNodeDefectCoeff,
      fourNodeBlockPolynomial, twoStepWeightReturn, wy0, wy1, wy2]
      using htransport0
  have ht1 :
      fourNodeWeightDefect lam S (twoStepWeightReturn lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightReturn lam w))
            (twoStepWeightReturn lam w) =
        fourNodeWeightDefect lam S (twoStepWeightMap lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightReturn lam w) := by
    simpa [fourNodeWeightDefect, fourNodeDefectCoeff,
      fourNodeBlockPolynomial, twoStepWeightReturn, wy1, wy2, wy3] using htransport1
  have hm0 : fourNodeWeightDefect lam S (twoStepWeightMap lam w) =
      fourNodeWeightMultiplier lam S w * fourNodeWeightDefect lam S w := by
    rw [fourNodeWeightMultiplier, div_mul_eq_mul_div]
    apply (eq_div_iff hL1).2
    calc
      fourNodeWeightDefect lam S (twoStepWeightMap lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightMap lam w) =
        fourNodeWeightDefect lam S w *
          fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
            (twoStepWeightMap lam w) := ht0
      _ = fourNodeTransportFactor lam S (fourNodeAlpha lam S w)
            (twoStepWeightMap lam w) * fourNodeWeightDefect lam S w := by ring
  have hm1 : fourNodeWeightDefect lam S (twoStepWeightReturn lam w) =
      fourNodeWeightMultiplier lam S (twoStepWeightMap lam w) *
        fourNodeWeightDefect lam S (twoStepWeightMap lam w) := by
    rw [fourNodeWeightMultiplier, div_mul_eq_mul_div]
    apply (eq_div_iff hL2).2
    calc
      fourNodeWeightDefect lam S (twoStepWeightReturn lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightReturn lam w))
            (twoStepWeightReturn lam w) =
        fourNodeWeightDefect lam S (twoStepWeightMap lam w) *
          fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightReturn lam w) := ht1
      _ = fourNodeTransportFactor lam S
            (fourNodeAlpha lam S (twoStepWeightMap lam w))
            (twoStepWeightReturn lam w) *
          fourNodeWeightDefect lam S (twoStepWeightMap lam w) := by ring
  constructor
  · rw [hm1, hm0]
    simp [fourNodeWeightReturnMultiplier]
    ring
  · rw [show fourNodeAlpha lam S (twoStepWeightReturn lam w) -
        fourNodeAlpha lam S w =
      (fourNodeAlpha lam S (twoStepWeightReturn lam w) -
          fourNodeAlpha lam S (twoStepWeightMap lam w)) +
        (fourNodeAlpha lam S (twoStepWeightMap lam w) -
          fourNodeAlpha lam S w) by ring,
      hd1, hd0, hm0]
    simp [fourNodeWeightReturnDriftCoeff]
    ring

end

end ProofProject
