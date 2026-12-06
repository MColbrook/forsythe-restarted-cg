module

public import RestartedCG.QuarticExampleWeightedCenter
public import RestartedCG.QuarticExampleWeightNormalBlock
public import RestartedCG.QuarticExampleIncomingNormDifferential
public import RestartedCG.QuarticExampleReverseLiftBounds
public import RestartedCG.QuarticExampleCoreLiftBoxes
public import RestartedCG.QuarticExampleRawAffineChart
public import ProofProject.RestartFourPhaseFullDifferential
public import ProofProject.RestartFourFixedSheetReturn

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1000000 in
theorem prescribedWeightNormal_zero_of_factor
    (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q a : ℝ) (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (n : Fin 4 → ℝ) (pnext : ℝ[X])
    (hpnext : pnext.natDegree ≤ 3)
    (hPos : ∀ i : Fin 6, 0 < restartFourWeightP d q a i)
    (hSlope : prescribedChartSlopeValue d q ≠ 0)
    (hFactor : prescribedIncomingLift d q a (n 0) (n 2) (n 3) (n 1) * restartFourQ q +
      restartFourP * pnext = C (n 1) + C (n 0) * restartFourLPolynomial d q a +
      restartFourDelta d q * (C (n 2) + C (n 3) * X))
    (hZero : prescribedKwt d q a n = 0) : n = 0 := by
  let ξ := restartFourCoreRoot d q
  let P := restartFourP
  let Q := restartFourQ q
  let Δ := restartFourDelta d q
  let D (i : Fin 6) := Δ.derivative.eval (ξ i)
  let C₀ := restartFourC
  let p := prescribedIncomingLift d q a (n 0) (n 2) (n 3) (n 1)
  let A (i : Fin 6) := P.eval (ξ i)
  let w := restartFourWeightP d q a
  let s (i : Fin 6) := prescribedCoreWeightSlope d i q
  let δ := prescribedCoreWeightVariation d q a p (n 1)
  have hC : C₀ ≠ 0 := by norm_num [C₀, restartFourC]
  have hData := hd
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hData
  obtain ⟨hOrdered, _, hCompletion, _, _, _, _, _⟩ := hAll q hq
  have hξ : Function.Injective ξ := by
    have hIndex : StrictMono restartFourCoreIndex := by
      rw [Fin.strictMono_iff_lt_succ]
      intro j
      fin_cases j <;> decide
    exact (hOrdered.1.comp hIndex).injective
  have hΔ (i : Fin 6) : Δ.eval (ξ i) = 0 := by
    change (restartFourDelta d q).eval (ξ i) = 0
    rw [restartFourDelta, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ξ])
  have hPQ (i : Fin 6) : A i * Q.eval (ξ i) = C₀ :=
    restartFour_coreRoot_product_eq_C hCompletion i
  have hA (i : Fin 6) : A i ≠ 0 := by
    intro hz
    have h := hPQ i
    rw [hz, zero_mul] at h
    exact hC h.symm
  have hDiv (R : ℝ[X]) (hR : R.natDegree < 5) : ∑ i : Fin 6, R.eval (ξ i) / D i = 0 := by
    have h := sum_eval_div_nodal_derivative_eq_zero ξ hξ hR
    simpa only [D, Δ, restartFourDelta, Lagrange.nodal, ξ] using h
  have hRaw (i : Fin 6) : w i = (ξ i - a) * Q.eval (ξ i) / D i := rfl
  have hSlopeRaw (i : Fin 6) : s i = -(Q.eval (ξ i)) / D i := rfl
  have hSumW : (∑ i : Fin 6, w i) = 1 := restartFourWeightP_sum_eq_one hξ
  have hQdegree : Q.natDegree < 5 := by
    change (restartFourQ q).natDegree < 5
    rw [(restartFourQ_isMonicOfDegree q).natDegree_eq]
    decide
  have hSumS : (∑ i : Fin 6, s i) = 0 := by
    simp_rw [hSlopeRaw, neg_div, Finset.sum_neg_distrib, hDiv Q hQdegree, neg_zero]
  have hTangent (j : Fin 4) : (∑ i : Fin 6, s i * A i * ξ i ^ (j : ℕ)) = 0 := by
    have hdeg : (X ^ (j : ℕ) : ℝ[X]).natDegree < 5 := by
      rw [natDegree_X_pow]
      omega
    calc
      _ = -C₀ * ∑ i : Fin 6, (X ^ (j : ℕ) : ℝ[X]).eval (ξ i) / D i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hSlopeRaw, eval_pow, eval_X, ← hPQ i]
        ring
      _ = _ := by rw [hDiv _ hdeg, mul_zero]
  have hWeightMom (j : Fin 4) : (∑ i : Fin 6, w i * A i * ξ i ^ (j : ℕ)) = 0 := by
    let R := (X - C a) * X ^ (j : ℕ)
    have hdeg : R.natDegree < 5 := by
      have hh : R.natDegree ≤ (X - C a : ℝ[X]).natDegree + (X ^ (j : ℕ) : ℝ[X]).natDegree :=
        natDegree_mul_le
      rw [natDegree_X_sub_C, natDegree_X_pow] at hh
      omega
    calc
      _ = C₀ * ∑ i : Fin 6, R.eval (ξ i) / D i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hRaw, ← hPQ i]
        simp only [R, eval_mul, eval_sub, eval_X, eval_C, eval_pow]
        ring
      _ = _ := by rw [hDiv R hdeg, mul_zero]
  have hMean : ∑ i : Fin 6, w i * (p.eval (ξ i) / A i) = n 1 / C₀ :=
    prescribedIncomingNormDifferential d q a p pnext (n 0) (n 1) (n 2) (n 3)
      hξ hΔ hPQ hpnext hFactor
  have hSumδ : (∑ i : Fin 6, δ i) = 0 := by
    calc
      _ = (n 1 / C₀) * (∑ i : Fin 6, w i) -
          ∑ i : Fin 6, w i * (p.eval (ξ i) / A i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change w i * (n 1 / C₀ - p.eval (ξ i) / A i) = _
        ring
      _ = _ := by rw [hSumW, hMean, mul_one, sub_self]
  have hpdeg : p.natDegree ≤ 3 :=
    prescribedIncomingLift_degree d q a (n 0) (n 2) (n 3) (n 1)
  have hpEval (x : ℝ) : p.eval x = ∑ j : Fin 4, p.coeff (j : ℕ) * x ^ (j : ℕ) := by
    rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hpdeg) x]
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j * x ^ j) 4).symm
  have hMoment (j : Fin 4) :
      (∑ i : Fin 6, δ i * A i * ξ i ^ (j : ℕ)) +
      (∑ i : Fin 6, w i * (∑ l : Fin 4, p.coeff (l : ℕ) * ξ i ^ (l : ℕ)) * ξ i ^ (j : ℕ)) = 0 := by
    simp_rw [← hpEval]
    calc
      _ = (n 1 / C₀) * ∑ i : Fin 6, w i * A i * ξ i ^ (j : ℕ) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change w i * (n 1 / C₀ - p.eval (ξ i) / A i) * A i * ξ i ^ (j : ℕ) +
          w i * p.eval (ξ i) * ξ i ^ (j : ℕ) = _
        field_simp [hA i]
        <;> ring
      _ = _ := by rw [hWeightMom j, mul_zero]
  have hRows (j : Fin 4) : δ (prescribedCoreNormalIndex j) -
      (s (prescribedCoreNormalIndex j) / s 0) * δ 0 = 0 :=
    congrFun hZero j
  have hCoeff := (prescribedWeightNormalKernel ξ w δ s A (fun j ↦ p.coeff (j : ℕ))
    hξ hPos hSlope hSumδ hSumS hRows hTangent hMoment).2
  have hpzero : p = 0 := by
    ext k
    by_cases h : k < 4
    · rw [coeff_zero]
      exact congrFun hCoeff ⟨k, h⟩
    · rw [coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  let S := (X - C a : ℝ[X])
  let L := restartFourLPolynomial d q a
  have hLift : S * (Q * p + P * pnext) =
      S * (Δ * (C (n 2) + C (n 3) * X) + C (n 1)) +
      Δ * C (n 0) + C (-(Δ.eval a) * n 0) := by
    change p * Q + P * pnext = C (n 1) + C (n 0) * L +
      Δ * (C (n 2) + C (n 3) * X) at hFactor
    rw [mul_comm Q p, hFactor]
    calc
      _ = S * (Δ * (C (n 2) + C (n 3) * X) + C (n 1)) + (S * L) * C (n 0) := by ring
      _ = _ := by
        rw [show S * L = Δ - C (Δ.eval a) from restartFourLPolynomial_identity d q a]
        simp only [map_mul, map_neg]
        ring
  have hn := prescribedReverseLiftBounds d hd q hq a ha
    p pnext (n 0) (n 2) (n 3) (n 1) (-(Δ.eval a) * n 0) 0 (by norm_num)
    (by simp [hpzero]) hLift
  funext j
  fin_cases j
  · change n 0 = 0
    exact abs_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using hn.1) (abs_nonneg _))
  · change n 1 = 0
    exact abs_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using hn.2.1) (abs_nonneg _))
  · change n 2 = 0
    exact abs_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using hn.2.2.1) (abs_nonneg _))
  · change n 3 = 0
    exact abs_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using hn.2.2.2) (abs_nonneg _))

set_option maxHeartbeats 1100000 in
theorem prescribedKwt_eq_zero_imp
    (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ)
    (qStar omega : ℝ)
    (hd : IsRestartFourAlgebraicHopfCertificate (restartFourDataOf α c v qStar omega))
    (q a : ℝ) (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (n : Fin 4 → ℝ) :
    prescribedKwt (restartFourDataOf α c v qStar omega) q a n = 0 → n = 0 := by
  intro hZero
  let d := restartFourDataOf α c v qStar omega
  let ξ := restartFourCoreRoot d q
  let a₀ := d.alpha q
  have hData := hd
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hData
  obtain ⟨_, _, hFactor, ha₀, _, _, _, hCore, _⟩ := hAll q hq
  have hξ := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective
  have hDistance : |a - a₀| < (1 : ℝ) / 8 := by
    obtain ⟨haL, haU⟩ := ha
    obtain ⟨hL, hU⟩ := ha₀
    change (2952193 : ℝ) / 10000000 ≤ a at haL
    change a ≤ (29521955 : ℝ) / 100000000 at haU
    change (2952193 : ℝ) / 10000000 ≤ a₀ at hL
    change a₀ ≤ (29521955 : ℝ) / 100000000 at hU
    exact abs_lt.mpr ⟨by linarith only [haL, hU], by linarith only [haU, hL]⟩
  have hGap :=
    (prescribedCoreLiftBoxes α c v qStar omega q hq a₀ ha₀).2.1
  have hTransport (i : Fin 6) (z : ℝ)
      (hz : 0 < (ξ i - a₀) * z / (restartFourDelta d q).derivative.eval (ξ i)) :
      0 < (ξ i - a) * z / (restartFourDelta d q).derivative.eval (ξ i) := by
    have hden : 0 < |ξ i - a₀| := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (hGap i)
    have hn : ξ i - a₀ ≠ 0 := abs_pos.mp hden
    have hR : |(a - a₀) / (ξ i - a₀)| < 1 := by
      rw [abs_div]
      exact (div_lt_one hden).2 (hDistance.trans_le (hGap i))
    have hp : 0 < 1 - (a - a₀) / (ξ i - a₀) :=
      sub_pos.mpr ((le_abs_self _).trans_lt hR)
    have hRel : ξ i - a = (1 - (a - a₀) / (ξ i - a₀)) * (ξ i - a₀) := by
      field_simp [hn]
      ring
    rw [hRel, mul_assoc, mul_div_assoc]
    exact mul_pos hp hz
  have hwp (i : Fin 6) : 0 < restartFourWeightP d q a i :=
    hTransport i ((restartFourQ q).eval (ξ i)) ((by positivity : 0 < (1 : ℝ) / 2 ^ 19).trans (hCore i).1)
  have hwq (i : Fin 6) : 0 < restartFourWeightQ d q a i :=
    hTransport i (restartFourP.eval (ξ i)) ((by positivity : 0 < (1 : ℝ) / 2 ^ 19).trans (hCore i).2.1)
  have hdet : (finiteMomentGram 4 ξ (restartFourWeightQ d q a)).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_of_positive_subsystem ξ _ (Fin.castAdd 2)
      (hξ.comp (Fin.castAdd_injective 4 2)) (fun i ↦ (hwq i).le) (fun i ↦ hwq _)
  let T := restartFourPhaseCoordinateLinearEquiv hq hFactor hξ hdet
  let x := T.symm (0,n)
  let base := restartFourPhaseCoefficientBase a
  have hx : (fderiv ℝ (restartFourPhaseCoordinateMap d q) base) x = (0,n) := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap hq hFactor hξ hdet]
    exact T.apply_symm_apply (0,n)
  let p := restartFourLowerVariationPolynomial x.2
  let pnext := restartFourLowerVariationPolynomial
    ((fderiv ℝ (restartFourPhasePartnerLowerCoefficients d q) base) x)
  let Δ := restartFourDelta d q
  have hPoly : p * restartFourQ q + restartFourP * pnext =
      C (n 1) + C (n 0) * restartFourLPolynomial d q a + Δ * (C (n 2) + C (n 3) * X) := by
    have h := restartFourPhaseCoordinateMap_fderiv_factorIdentity hFactor hξ hdet x
    let out := (fderiv ℝ (restartFourPhaseCoordinateMap d q) base) x
    change p * restartFourQ q + restartFourP * pnext =
      C (out.2 1) + C (out.2 0) * restartFourLPolynomial d q a +
        Δ * (C (out.2 2) + C (out.2 3) * X) at h
    change out = (0,n) at hx
    simpa only [hx] using h
  have hp : p = prescribedIncomingLift d q a (n 0) (n 2) (n 3) (n 1) := by
    apply prescribedIncomingLift_unique d q a (n 0) (n 2) (n 3) (n 1) p
      (restartFourLowerVariationPolynomial_natDegree_le_three x.2)
    intro i
    let r := restartFourPRoot i
    have hgap := prescribedLiftRootSeparation q hq a ha i
    have hne : r ≠ a := by
      intro h
      have h' : (1 : ℝ) / 2 < |r - a| := hgap.2.1
      rw [h, sub_self, abs_zero] at h'
      linarith
    have hQ : (restartFourQ q).eval r ≠ 0 := abs_pos.mp (zero_lt_one.trans hgap.2.2)
    have hP : restartFourP.eval r = 0 := by
      change restartFourP.eval (restartFourPRoot i) = 0
      rw [restartFourP, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hEval := congrArg (fun F : ℝ[X] ↦ F.eval r) hPoly
    simp only [eval_mul, eval_add, eval_C, eval_X, hP, zero_mul, add_zero] at hEval
    rw [restartFourLPolynomial_eval_eq d q a hne] at hEval
    change p.eval r =
      (Δ.eval r * (n 2 + n 3 * r) + n 1 + ((Δ.eval r - Δ.eval a) / (r-a)) * n 0) /
        (restartFourQ q).eval r
    apply (eq_div_iff hQ).2
    rw [hEval]
    ring
  have hSlope : prescribedChartSlopeValue d q ≠ 0 := by
    have h := (prescribedRawAffineChart α c v qStar omega q hq).1
    exact ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 16).trans h)
  exact prescribedWeightNormal_zero_of_factor d hd q a hq ha n pnext
    (restartFourLowerVariationPolynomial_natDegree_le_three _) hwp hSlope (hp ▸ hPoly) hZero

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightNormal_zero_of_factor
#print axioms ForsytheCG.prescribedKwt_eq_zero_imp
