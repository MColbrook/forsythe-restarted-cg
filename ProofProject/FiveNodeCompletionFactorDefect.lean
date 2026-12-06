module

public import ProofProject.FiveNodeCompletionActualTransverseTail
public import ProofProject.SixNodeExternalResponse

@[expose] public section


/-!
# Exact top-coefficient defect on the virtual five-node face

The returned affine factor normal is determined entirely by the degree-seven
defect left after subtracting the limiting nodal sextic. This module gives
that fact without regularity, positivity, or division hypotheses. It is the
algebraic reduction used before the local Taylor estimate.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

theorem sixNodeCanonicalCubic_eq_threeStepWeightPolynomial
    (lam w : Fin 6 → ℝ) :
    sixNodeCanonicalCubic lam w = threeStepWeightPolynomial lam w := by
  rfl

theorem sixNodeCanonicalCubic_fiveNodeVirtualWeight
    (mu w : Fin 5 → ℝ) (alpha : ℝ) :
    sixNodeCanonicalCubic (fiveNodeVirtualSpectrum mu alpha)
        (fiveNodeVirtualWeight w) =
      threeStepWeightPolynomial mu w := by
  rw [sixNodeCanonicalCubic_eq_threeStepWeightPolynomial,
    threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
  rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
    sixNodeFaceRestriction_last_fiveNodeVirtualWeight]

theorem sixNodeCanonicalCubic_map_fiveNodeVirtualWeight
    (mu w : Fin 5 → ℝ) (alpha : ℝ) :
    sixNodeCanonicalCubic (fiveNodeVirtualSpectrum mu alpha)
        (threeStepWeightMap (fiveNodeVirtualSpectrum mu alpha)
          (fiveNodeVirtualWeight w)) =
      threeStepWeightPolynomial mu (threeStepWeightMap mu w) := by
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  have hzero : w6 (Fin.last 5) = 0 := fiveNodeVirtualWeight_last w
  have hmapZero : (threeStepWeightMap lam6 w6) (Fin.last 5) = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  rw [sixNodeCanonicalCubic_eq_threeStepWeightPolynomial,
    threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero hmapZero]
  congr 2
  · exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha
  · funext i
    rw [sixNodeFaceRestriction_apply, Fin.succAbove_last]
    have hface := threeStepWeightMap_sixNode_face
      (lam := lam6) hzero i
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
        exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      show sixNodeFaceRestriction (Fin.last 5) w6 = w by
        exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight w] at hface
    simpa only [Fin.succAbove_last] using hface

/-- Adding a degree-at-most-seven error to a monic sextic times a monic
quadratic adds exactly the affine top quotient of that error to the recovered
quadratic. -/
theorem sixNodeMonicSexticTopQuotient_add_affineDefect
    {D K E : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hK : K.IsMonicOfDegree 2)
    (hE : E.natDegree ≤ 7) :
    sixNodeMonicSexticTopQuotient D (D * K + E) =
      K + sixNodeMonicSexticAffineTopQuotient D E := by
  have hE8 : E.coeff 8 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hE.trans_lt (by omega))
  have hDK8 : (D * K).coeff 8 = 1 :=
    sixNode_coeff_monicSix_mul_monicTwo_eight hD hK
  have hDK7 : (D * K).coeff 7 = D.coeff 5 + K.coeff 1 :=
    sixNode_coeff_monicSix_mul_monicTwo_seven hD hK
  have hDK6 : (D * K).coeff 6 =
      D.coeff 4 + D.coeff 5 * K.coeff 1 + K.coeff 0 :=
    sixNode_coeff_monicSix_mul_monicTwo_six hD hK
  have hG8 : (D * K + E).coeff 8 = 1 := by
    rw [Polynomial.coeff_add, hDK8, hE8, add_zero]
  have hG7 : (D * K + E).coeff 7 =
      D.coeff 5 + K.coeff 1 + E.coeff 7 := by
    rw [Polynomial.coeff_add, hDK7]
  have hG6 : (D * K + E).coeff 6 =
      D.coeff 4 + D.coeff 5 * K.coeff 1 + K.coeff 0 + E.coeff 6 := by
    rw [Polynomial.coeff_add, hDK6]
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp [hG8, hG7, hG6]
    ring
  by_cases h1 : n = 1
  · subst n
    simp [hG8, hG7]
    ring
  by_cases h2 : n = 2
  · subst n
    have hK2 : K.coeff 2 = 1 :=
      (Polynomial.isMonicOfDegree_iff K 2).mp hK |>.2
    simp [hG8, hK2, sixNodeMonicSexticAffineTopQuotient]
  · have hn : 2 < n := by omega
    have htop :
        (sixNodeMonicSexticTopQuotient D (D * K + E)).natDegree ≤ 2 :=
      (sixNodeMonicSexticTopQuotient_isMonicOfDegree hG8).natDegree_eq.le
    have haff :
        (sixNodeMonicSexticAffineTopQuotient D E).natDegree ≤ 1 := by
      unfold sixNodeMonicSexticAffineTopQuotient
      calc
        (C (E.coeff 7) * X +
              C (E.coeff 6 - D.coeff 5 * E.coeff 7)).natDegree ≤
            max (C (E.coeff 7) * X).natDegree
              (C (E.coeff 6 - D.coeff 5 * E.coeff 7)).natDegree :=
          Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by
          apply max_le
          · exact (Polynomial.natDegree_C_mul_le _ _).trans
              Polynomial.natDegree_X_le
          · rw [Polynomial.natDegree_C]
            omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (htop.trans_lt hn),
      Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hK.natDegree_eq.trans_lt hn),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (haff.trans_lt (by omega)), zero_add]

/-- Consequently, the affine normal is exactly the affine top quotient of
the degree-seven factor defect. -/
theorem sixNodeMonicSexticTopQuotient_sub_eq_affineDefect
    {D K E : ℝ[X]}
    (hD : D.IsMonicOfDegree 6)
    (hK : K.IsMonicOfDegree 2)
    (hE : E.natDegree ≤ 7) :
    sixNodeMonicSexticTopQuotient D (D * K + E) - K =
      sixNodeMonicSexticAffineTopQuotient D E := by
  rw [sixNodeMonicSexticTopQuotient_add_affineDefect hD hK hE]
  abel

/-- The explicit factor normal is the affine top quotient of the product of
the recovered quadratic with the current cubic-product defect.  This is an
identity of the formulas and does not use a canonical factor-chain witness. -/
theorem sixNodeExplicitFactorNormal_eq_affineFactorDefect
    {lam w : Fin 6 → ℝ}
    (hK : (sixNodeExplicitRecoveredQuadratic lam w).IsMonicOfDegree 2) :
    sixNodeExplicitFactorNormal lam w =
      sixNodeMonicSexticAffineTopQuotient
        (sixNodeNodalPolynomial lam)
        (sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeCanonicalCubic lam w *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam w) -
            sixNodeNodalPolynomial lam)) := by
  let D := sixNodeNodalPolynomial lam
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let R := P * Q - D
  let E := K * R
  have hD : D.IsMonicOfDegree 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree lam
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree lam w
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q] using sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam w)
  have hPQ : (P * Q).IsMonicOfDegree 6 := by
    simpa using hP.mul hQ
  have hR : R.natDegree ≤ 5 := by
    have hlt : R.natDegree < 6 := by
      exact hPQ.natDegree_sub_lt (by omega) hD
    omega
  have hE : E.natDegree ≤ 7 := by
    calc
      E.natDegree ≤ K.natDegree + R.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 2 + 5 := Nat.add_le_add hK.natDegree_eq.le hR
      _ = 7 := by omega
  have hproduct :
      sixNodeExplicitFactorProduct lam w = D * K + E := by
    dsimp [sixNodeExplicitFactorProduct, D, K, P, Q, R, E]
    ring
  unfold sixNodeExplicitFactorNormal sixNodeExplicitFactorQuotient
  rw [hproduct]
  simpa [D, K, P, Q, R, E] using
    sixNodeMonicSexticTopQuotient_sub_eq_affineDefect hD hK hE

/-- Only the top two coefficients of a degree-five cubic-product defect can
enter after multiplication by a monic recovered quadratic. -/
theorem monicQuadratic_mul_degreeFive_top_coefficients
    {K R : ℝ[X]}
    (hK : K.IsMonicOfDegree 2)
    (hR : R.natDegree ≤ 5) :
    (K * R).coeff 7 = R.coeff 5 ∧
      (K * R).coeff 6 = R.coeff 4 + K.coeff 1 * R.coeff 5 := by
  have hK2 : K.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff K 2).mp hK |>.2
  have hKzero (n : ℕ) (hn : 2 < n) : K.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hK.natDegree_eq.trans_lt hn)
  have hR6 : R.coeff 6 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR7 : R.coeff 7 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  constructor
  · norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hKzero, hR6, hR7, hK2]
  · norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hKzero, hR6, hK2]
    ring

/-- Degree-four coefficient of a product of two monic cubics. -/
theorem monicCubic_mul_monicCubic_coeff_four
    {P Q : ℝ[X]}
    (hP : P.IsMonicOfDegree 3)
    (hQ : Q.IsMonicOfDegree 3) :
    (P * Q).coeff 4 =
      P.coeff 1 + P.coeff 2 * Q.coeff 2 + Q.coeff 1 := by
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  have hQ3 : Q.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hPzero (n : ℕ) (hn : 3 < n) : P.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hn)
  have hQzero (n : ℕ) (hn : 3 < n) : Q.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)
  norm_num [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, hPzero, hQzero, hP3, hQ3]

/-- Evaluation form of the preceding reduction.  This is the smallest exact
quantity whose convergence to zero is needed for `a_n,e_n,q_n → 0`. -/
theorem sixNodeMonicSexticAffineTopQuotient_mul_defect_eval
    {D K R : ℝ[X]} (x : ℝ)
    (hK : K.IsMonicOfDegree 2)
    (hR : R.natDegree ≤ 5) :
    (sixNodeMonicSexticAffineTopQuotient D (K * R)).eval x =
      R.coeff 4 + (x + K.coeff 1 - D.coeff 5) * R.coeff 5 := by
  obtain ⟨h7, h6⟩ := monicQuadratic_mul_degreeFive_top_coefficients hK hR
  simp [sixNodeMonicSexticAffineTopQuotient, h7, h6]
  ring

/-- The current product defect from the completed nodal sextic on a virtual
five-node face. -/
def fiveNodeVirtualCubicProductDefect
    (mu : Fin 5 → ℝ) (alpha : ℝ) (w : Fin 5 → ℝ) : ℝ[X] :=
  threeStepWeightPolynomial mu w *
      threeStepWeightPolynomial mu (threeStepWeightMap mu w) -
    fiveNodeCompletedNodalPolynomial mu alpha

/-- The preceding product defect on the actual ordered completion tail. -/
def fiveNodeCompletionActualProductDefect
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) (n : ℕ) : ℝ[X] :=
  fiveNodeVirtualCubicProductDefect
    (orderedCompletionSpectrum hlam data hcard) alpha
    (orderedCompletionRetraction hlam data hcard n)

/-- The two theorem-bearing top coefficients of the actual product defect
both tend to zero.  Lower coefficients and the limiting constant energy do
not enter the transverse normal. -/
theorem fiveNodeCompletionActualProductDefect_top_tendsto_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    Tendsto
        (fun n ↦ (fiveNodeCompletionActualProductDefect
          hlam data hcard alpha n).coeff 5) Filter.atTop (nhds 0) ∧
      Tendsto
        (fun n ↦ (fiveNodeCompletionActualProductDefect
          hlam data hcard alpha n).coeff 4) Filter.atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let a : ℕ → Fin 3 → ℝ := fun n ↦ generalMonicCoefficients 3 mu (w n)
  let b : ℕ → Fin 3 → ℝ := fun n ↦
    generalMonicCoefficients 3 mu (threeStepWeightMap mu (w n))
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy = D := by
    dsimp only [D]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange, ← hnodal]
    exact hfactor
  have hD5 : D.coeff 5 = data.cEven 2 + data.cOdd 2 := by
    rw [← hfactorOrdered]
    unfold threeStepCompletionPolynomial
    rw [Polynomial.coeff_sub, Polynomial.coeff_C,
      if_neg (by omega : (5 : ℕ) ≠ 0), sub_zero,
      fiveNode_monicCubic_mul_monicCubic_coeff_five
        (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
        (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)]
    simp [threeStepLimitPolynomial]
  have hD4 : D.coeff 4 =
      data.cEven 1 + data.cEven 2 * data.cOdd 2 + data.cOdd 1 := by
    rw [← hfactorOrdered]
    unfold threeStepCompletionPolynomial
    rw [Polynomial.coeff_sub, Polynomial.coeff_C,
      if_neg (by omega : (4 : ℕ) ≠ 0), sub_zero,
      monicCubic_mul_monicCubic_coeff_four
        (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
        (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)]
    simp [threeStepLimitPolynomial]
  have haT : Tendsto a Filter.atTop (nhds data.cEven) := by
    simpa only [a, mu, w] using
      data.ordered_retraction_coefficients_tendsto_even
        hlam hblock hcard
  have hbT : Tendsto b Filter.atTop (nhds data.cOdd) := by
    simpa only [b, mu, w] using
      data.ordered_retraction_map_coefficients_tendsto_odd
        hlam hblock hcard
  have ha1 := tendsto_pi_nhds.1 haT (1 : Fin 3)
  have ha2 := tendsto_pi_nhds.1 haT (2 : Fin 3)
  have hb1 := tendsto_pi_nhds.1 hbT (1 : Fin 3)
  have hb2 := tendsto_pi_nhds.1 hbT (2 : Fin 3)
  have hR5 (n : ℕ) :
      (fiveNodeCompletionActualProductDefect
          hlam data hcard alpha n).coeff 5 =
        a n 2 + b n 2 - (data.cEven 2 + data.cOdd 2) := by
    let P := threeStepWeightPolynomial mu (w n)
    let Q := threeStepWeightPolynomial mu (threeStepWeightMap mu (w n))
    have hP : P.IsMonicOfDegree 3 := by
      simpa [P] using threeStepWeightPolynomial_isMonicOfDegree mu (w n)
    have hQ : Q.IsMonicOfDegree 3 := by
      simpa [Q] using threeStepWeightPolynomial_isMonicOfDegree mu
        (threeStepWeightMap mu (w n))
    unfold fiveNodeCompletionActualProductDefect
      fiveNodeVirtualCubicProductDefect
    rw [Polynomial.coeff_sub,
      fiveNode_monicCubic_mul_monicCubic_coeff_five hP hQ]
    change P.coeff 2 + Q.coeff 2 - D.coeff 5 = _
    rw [hD5]
    simp [P, Q, a, b, threeStepWeightPolynomial,
      threeStepLimitPolynomial]
  have hR4 (n : ℕ) :
      (fiveNodeCompletionActualProductDefect
          hlam data hcard alpha n).coeff 4 =
        a n 1 + a n 2 * b n 2 + b n 1 -
          (data.cEven 1 + data.cEven 2 * data.cOdd 2 + data.cOdd 1) := by
    let P := threeStepWeightPolynomial mu (w n)
    let Q := threeStepWeightPolynomial mu (threeStepWeightMap mu (w n))
    have hP : P.IsMonicOfDegree 3 := by
      simpa [P] using threeStepWeightPolynomial_isMonicOfDegree mu (w n)
    have hQ : Q.IsMonicOfDegree 3 := by
      simpa [Q] using threeStepWeightPolynomial_isMonicOfDegree mu
        (threeStepWeightMap mu (w n))
    unfold fiveNodeCompletionActualProductDefect
      fiveNodeVirtualCubicProductDefect
    rw [Polynomial.coeff_sub,
      monicCubic_mul_monicCubic_coeff_four hP hQ]
    change P.coeff 1 + P.coeff 2 * Q.coeff 2 + Q.coeff 1 -
      D.coeff 4 = _
    rw [hD4]
    simp [P, Q, a, b, threeStepWeightPolynomial,
      threeStepLimitPolynomial]
  constructor
  · have ht := (ha2.add hb2).sub
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ data.cEven 2 + data.cOdd 2)
        Filter.atTop (nhds (data.cEven 2 + data.cOdd 2)))
    have hz : data.cEven 2 + data.cOdd 2 -
        (data.cEven 2 + data.cOdd 2) = 0 := by ring
    rw [hz] at ht
    exact ht.congr' (Filter.Eventually.of_forall fun n ↦ (hR5 n).symm)
  · have ht := ((ha1.add (ha2.mul hb2)).add hb1).sub
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦
          data.cEven 1 + data.cEven 2 * data.cOdd 2 + data.cOdd 1)
        Filter.atTop
          (nhds (data.cEven 1 + data.cEven 2 * data.cOdd 2 + data.cOdd 1)))
    have hz :
        (data.cEven 1 + data.cEven 2 * data.cOdd 2 + data.cOdd 1) -
          (data.cEven 1 + data.cEven 2 * data.cOdd 2 + data.cOdd 1) = 0 := by
      ring
    rw [hz] at ht
    exact ht.congr' (Filter.Eventually.of_forall fun n ↦ (hR4 n).symm)

/-- Exact virtual-face specialization of the affine-defect formula. -/
theorem fiveNodeVirtualFactorNormal_eq_affineFactorDefect
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    fiveNodeVirtualFactorNormal mu alpha w =
      sixNodeMonicSexticAffineTopQuotient
        (fiveNodeCompletedNodalPolynomial mu alpha)
        (((X - C (fiveNodeCurrentRecoveryPivot mu w)) * (X - C alpha)) *
          fiveNodeVirtualCubicProductDefect mu alpha w) := by
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let K := sixNodeExplicitRecoveredQuadratic lam6 w6
  have hKFormula : K =
      (X - C (fiveNodeCurrentRecoveryPivot mu w)) * (X - C alpha) := by
    simpa [K, lam6, w6] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu halpha hw
  have hK : K.IsMonicOfDegree 2 := by
    rw [hKFormula]
    exact (Polynomial.isMonicOfDegree_X_sub_one _).mul
      (Polynomial.isMonicOfDegree_X_sub_one _)
  have hnormal := sixNodeExplicitFactorNormal_eq_affineFactorDefect
    (lam := lam6) (w := w6) hK
  dsimp only [K] at hKFormula
  dsimp only [lam6, w6] at hnormal
  rw [hKFormula,
    sixNodeNodalPolynomial_fiveNodeVirtualSpectrum,
    ← fiveNodeCompletedNodalPolynomial_eq_lagrange] at hnormal
  rw [sixNodeCanonicalCubic_fiveNodeVirtualWeight,
    sixNodeCanonicalCubic_map_fiveNodeVirtualWeight] at hnormal
  simpa [fiveNodeVirtualFactorNormal, lam6, w6,
    fiveNodeVirtualCubicProductDefect] using hnormal

/-- Exact value of the virtual normal at the current recovery pivot.  The
moving pivot cancels out of the coefficient multiplying the degree-five
defect. -/
theorem fiveNodeVirtualFactorNormal_eval_currentPivot_eq_defectTop
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    (fiveNodeVirtualFactorNormal mu alpha w).eval
        (fiveNodeCurrentRecoveryPivot mu w) =
      R.coeff 4 +
        (-alpha - (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5) *
          R.coeff 5 := by
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let K : ℝ[X] := (X - C theta) * (X - C alpha)
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  have hK : K.IsMonicOfDegree 2 := by
    exact (Polynomial.isMonicOfDegree_X_sub_one _).mul
      (Polynomial.isMonicOfDegree_X_sub_one _)
  have hD : D.IsMonicOfDegree 6 := by
    rw [show D = sixNodeNodalPolynomial
        (fiveNodeVirtualSpectrum mu alpha) by
      calc
        D = Lagrange.nodal Finset.univ mu * (X - C alpha) := by
          exact fiveNodeCompletedNodalPolynomial_eq_lagrange mu alpha
        _ = sixNodeNodalPolynomial (fiveNodeVirtualSpectrum mu alpha) :=
          (sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha).symm]
    exact sixNodeNodalPolynomial_isMonicOfDegree _
  have hP : (threeStepWeightPolynomial mu w).IsMonicOfDegree 3 :=
    threeStepWeightPolynomial_isMonicOfDegree mu w
  have hQ : (threeStepWeightPolynomial mu
      (threeStepWeightMap mu w)).IsMonicOfDegree 3 :=
    threeStepWeightPolynomial_isMonicOfDegree mu _
  have hR : R.natDegree ≤ 5 := by
    have hPQ : (threeStepWeightPolynomial mu w *
        threeStepWeightPolynomial mu (threeStepWeightMap mu w)).IsMonicOfDegree 6 := by
      simpa using hP.mul hQ
    have hlt : R.natDegree < 6 := by
      exact hPQ.natDegree_sub_lt (by omega) hD
    omega
  rw [fiveNodeVirtualFactorNormal_eq_affineFactorDefect hmu halpha hw]
  change (sixNodeMonicSexticAffineTopQuotient D (K * R)).eval theta = _
  rw [sixNodeMonicSexticAffineTopQuotient_mul_defect_eval theta hK hR]
  have hK1 : K.coeff 1 = -(theta + alpha) := by
    dsimp only [K]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    ring
  rw [hK1]
  dsimp only [theta, D, R]
  ring

/-- Exact value at the missing root.  This is the numerator of the adapted
source coordinate `q`. -/
theorem fiveNodeVirtualFactorNormal_eval_missingRoot_eq_defectTop
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i) :
    let R := fiveNodeVirtualCubicProductDefect mu alpha w
    (fiveNodeVirtualFactorNormal mu alpha w).eval alpha =
      R.coeff 4 +
        (-fiveNodeCurrentRecoveryPivot mu w -
            (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5) *
          R.coeff 5 := by
  let theta := fiveNodeCurrentRecoveryPivot mu w
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let K : ℝ[X] := (X - C theta) * (X - C alpha)
  let R := fiveNodeVirtualCubicProductDefect mu alpha w
  have hK : K.IsMonicOfDegree 2 := by
    exact (Polynomial.isMonicOfDegree_X_sub_one _).mul
      (Polynomial.isMonicOfDegree_X_sub_one _)
  have hD : D.IsMonicOfDegree 6 := by
    rw [show D = sixNodeNodalPolynomial
        (fiveNodeVirtualSpectrum mu alpha) by
      calc
        D = Lagrange.nodal Finset.univ mu * (X - C alpha) := by
          exact fiveNodeCompletedNodalPolynomial_eq_lagrange mu alpha
        _ = sixNodeNodalPolynomial (fiveNodeVirtualSpectrum mu alpha) :=
          (sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha).symm]
    exact sixNodeNodalPolynomial_isMonicOfDegree _
  have hP : (threeStepWeightPolynomial mu w).IsMonicOfDegree 3 :=
    threeStepWeightPolynomial_isMonicOfDegree mu w
  have hQ : (threeStepWeightPolynomial mu
      (threeStepWeightMap mu w)).IsMonicOfDegree 3 :=
    threeStepWeightPolynomial_isMonicOfDegree mu _
  have hR : R.natDegree ≤ 5 := by
    have hPQ : (threeStepWeightPolynomial mu w *
        threeStepWeightPolynomial mu (threeStepWeightMap mu w)).IsMonicOfDegree 6 := by
      simpa using hP.mul hQ
    have hlt : R.natDegree < 6 := by
      exact hPQ.natDegree_sub_lt (by omega) hD
    omega
  rw [fiveNodeVirtualFactorNormal_eq_affineFactorDefect hmu halpha hw]
  change (sixNodeMonicSexticAffineTopQuotient D (K * R)).eval alpha = _
  rw [sixNodeMonicSexticAffineTopQuotient_mul_defect_eval alpha hK hR]
  have hK1 : K.coeff 1 = -(theta + alpha) := by
    dsimp only [K]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    ring
  rw [hK1]
  dsimp only [theta, D, R]
  ring

/-- On the actual completion tail, the factor normal at the moving recovery
pivot tends to zero. -/
theorem fiveNodeCompletion_factorNormal_eval_currentPivot_tendsto_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    Tendsto
      (fun n ↦
        (fiveNodeVirtualFactorNormal
          (orderedCompletionSpectrum hlam data hcard) alpha
          (orderedCompletionRetraction hlam data hcard n)).eval
            (fiveNodeCurrentRecoveryPivot
              (orderedCompletionSpectrum hlam data hcard)
              (orderedCompletionRetraction hlam data hcard n)))
      atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let R : ℕ → ℝ[X] := fun n ↦
    fiveNodeCompletionActualProductDefect hlam data hcard alpha n
  let c : ℝ :=
    -alpha - (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k j ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
        hcard n i
  have htop := fiveNodeCompletionActualProductDefect_top_tendsto_zero
    hlam hblock data hcard hfactor
  have hsum : Tendsto
      (fun n ↦ (R n).coeff 4 + c * (R n).coeff 5)
      atTop (nhds 0) := by
    have ht := htop.2.add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ c) atTop (nhds c)).mul
        (by simpa [R] using htop.1))
    convert ht using 1 <;> simp [R]
  apply hsum.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    have hvalue := fiveNodeVirtualFactorNormal_eval_currentPivot_eq_defectTop
      hmu halpha (hw n)
    simpa [mu, w, R, c, fiveNodeCompletionActualProductDefect] using
      hvalue.symm

/-- Hence the actual intrinsic normal `a_n = -U_n(theta_n)` tends to zero. -/
theorem fiveNodeCompletionActualTransverseA_tendsto_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    Tendsto (fiveNodeCompletionActualTransverseA
      hlam data hcard alpha) atTop (nhds 0) := by
  have h := fiveNodeCompletion_factorNormal_eval_currentPivot_tendsto_zero
    hlam hblock hnonzero data hcard halpha hfactor
  change Tendsto
    (fun n ↦ -(fiveNodeVirtualFactorNormal
      (orderedCompletionSpectrum hlam data hcard) alpha
      (orderedCompletionRetraction hlam data hcard n)).eval
        (fiveNodeCurrentRecoveryPivot
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)))
    atTop (nhds 0)
  simpa only [neg_zero] using h.neg

/-- The factor normal evaluated at the missing root also tends to zero.  The
only moving multiplier is the bounded positive-weight pivot. -/
theorem fiveNodeCompletion_factorNormal_eval_missingRoot_tendsto_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    Tendsto
      (fun n ↦
        (fiveNodeVirtualFactorNormal
          (orderedCompletionSpectrum hlam data hcard) alpha
          (orderedCompletionRetraction hlam data hcard n)).eval alpha)
      atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let theta : ℕ → ℝ := fun n ↦ fiveNodeCurrentRecoveryPivot mu (w n)
  let R : ℕ → ℝ[X] := fun n ↦
    fiveNodeCompletionActualProductDefect hlam data hcard alpha n
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let M : ℝ := ∑ i : Fin 5, |mu i|
  let B : ℝ := M + |D.coeff 5|
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    simpa [w] using
      data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k j ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
        hcard n i
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnode (i : Fin 5) : |mu i| ≤ M := by
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (mu j))
      (Finset.mem_univ i)
  have hthetaAbs (n : ℕ) : |theta n| ≤ M := by
    have hpivot : fiveNodePivot mu (w n) ∈ Set.Icc (-M) M := by
      apply fiveNodePivot_mem_Icc hmu (hw n)
      · intro i
        exact (abs_le.mp (hnode i)).1
      · intro i
        exact (le_abs_self (mu i)).trans (hnode i)
    dsimp only [theta]
    rw [fiveNodeCurrentRecoveryPivot_eq_pivot hmu (hw n)]
    exact abs_le.mpr hpivot
  have hcoeffBound (n : ℕ) :
      |-theta n - D.coeff 5| ≤ B := by
    calc
      |-theta n - D.coeff 5| ≤ |-theta n| + |-D.coeff 5| :=
        abs_add_le _ _
      _ = |theta n| + |D.coeff 5| := by rw [abs_neg, abs_neg]
      _ ≤ M + |D.coeff 5| := add_le_add (hthetaAbs n) le_rfl
      _ = B := rfl
  have htop := fiveNodeCompletionActualProductDefect_top_tendsto_zero
    hlam hblock data hcard hfactor
  have hR5abs : Tendsto (fun n ↦ |(R n).coeff 5|) atTop (nhds 0) := by
    simpa [R] using htop.1.abs
  have hscaled : Tendsto (fun n ↦ B * |(R n).coeff 5|)
      atTop (nhds 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ B)
      atTop (nhds B)).mul hR5abs
    convert ht using 1 <;> simp
  have hprodAbs : Tendsto
      (fun n ↦ |(-theta n - D.coeff 5) * (R n).coeff 5|)
      atTop (nhds 0) := by
    apply squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun n ↦ ?_) hscaled
    rw [abs_mul]
    exact mul_le_mul (hcoeffBound n) le_rfl (abs_nonneg _) (by
      exact add_nonneg hM (abs_nonneg _))
  have hprod : Tendsto
      (fun n ↦ (-theta n - D.coeff 5) * (R n).coeff 5)
      atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs] using hprodAbs
  have hsum : Tendsto
      (fun n ↦ (R n).coeff 4 +
        (-theta n - D.coeff 5) * (R n).coeff 5)
      atTop (nhds 0) := by
    have ht := htop.2.add hprod
    convert ht using 1 <;> simp [R]
  apply hsum.congr'
  exact Filter.Eventually.of_forall fun n ↦ by
    have hvalue := fiveNodeVirtualFactorNormal_eval_missingRoot_eq_defectTop
      hmu halpha (hw n)
    simpa [mu, w, theta, R, D,
      fiveNodeCompletionActualProductDefect] using hvalue.symm

/-- Division by a moving gap bounded uniformly away from zero preserves
convergence to zero; the adapted sign is harmless. -/
theorem tendsto_signed_neg_div_zero_of_uniform_gap
    {u g : ℕ → ℝ}
    (hu : Tendsto u atTop (nhds 0))
    {g0 : ℝ} (hg0 : 0 < g0)
    (hgap : ∀ᶠ n in atTop, g0 ≤ |g n|) :
    Tendsto (fun n ↦ Real.sign (g n) * (-u n / g n))
      atTop (nhds 0) := by
  have hscaled : Tendsto (fun n ↦ |u n| / g0) atTop (nhds 0) := by
    have ht := hu.abs.div_const g0
    simpa only [abs_zero, zero_div] using ht
  have habs : Tendsto
      (fun n ↦ |Real.sign (g n) * (-u n / g n)|)
      atTop (nhds 0) := by
    apply squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦ abs_nonneg _)
      ?_ hscaled
    filter_upwards [hgap] with n hgn
    have hgne : g n ≠ 0 := by
      exact abs_ne_zero.mp (ne_of_gt (hg0.trans_le hgn))
    have hratio : |u n| / |g n| ≤ |u n| / g0 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv : |g n|⁻¹ ≤ g0⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hg0 hgn
      exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    rcases Real.sign_apply_eq_of_ne_zero (g n) hgne with hs | hs
    · rw [hs]
      simpa only [neg_mul, one_mul, abs_neg, abs_div] using hratio
    · rw [hs]
      simpa only [one_mul, abs_div, abs_neg] using hratio
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

/-- The actual adapted transverse coordinate tends to zero as soon as its
labelled missing root stays uniformly separated from the moving pivot. -/
theorem fiveNodeCompletionActualTransverseQ_tendsto_zero_of_uniform_gap
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (halpha : ∀ i,
      alpha ≠ orderedCompletionSpectrum hlam data hcard i)
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {g0 : ℝ} (hg0 : 0 < g0)
    (hgap : ∀ᶠ n in atTop,
      g0 ≤ |alpha - fiveNodeCurrentRecoveryPivot
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n)|) :
    Tendsto (fiveNodeCompletionActualTransverseQ
      hlam data hcard alpha) atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦
    (fiveNodeVirtualFactorNormal
      (orderedCompletionSpectrum hlam data hcard) alpha
      (orderedCompletionRetraction hlam data hcard n)).eval alpha
  let g : ℕ → ℝ := fun n ↦
    alpha - fiveNodeCurrentRecoveryPivot
      (orderedCompletionSpectrum hlam data hcard)
      (orderedCompletionRetraction hlam data hcard n)
  have hu : Tendsto u atTop (nhds 0) := by
    simpa [u] using
      fiveNodeCompletion_factorNormal_eval_missingRoot_tendsto_zero
        hlam hblock hnonzero data hcard halpha hfactor
  have hq := tendsto_signed_neg_div_zero_of_uniform_gap hu hg0
    (by simpa [g] using hgap)
  change Tendsto (fun n ↦ Real.sign (g n) * (-u n / g n))
    atTop (nhds 0)
  exact hq

end

end ProofProject
