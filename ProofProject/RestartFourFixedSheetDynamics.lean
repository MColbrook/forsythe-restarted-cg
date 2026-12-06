module

public import ProofProject.RestartFourFixedSheetRecognition

@[expose] public section


/-!
# Exact energies and updates on the restart-four fixed sheet
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

theorem restartFourEmbeddedWeightP_monicEnergy_eq_C
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    ∑ i : Fin 8, restartFourEmbeddedWeightP d q a i *
        restartFourP.eval (restartFourSelectedSpectrum d q i) ^ 2 =
      restartFourC := by
  let R : Polynomial ℝ := (X - C a) * restartFourP
  have hRmonic : IsMonicOfDegree R 5 := by
    exact (isMonicOfDegree_X_sub_one a).mul restartFourP_isMonicOfDegree
  have hlag := sum_eval_div_nodal_derivative_eq_one
    (restartFourCoreRoot d q) hcore hRmonic.monic hRmonic.natDegree_eq
  have hlag' :
      (∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            restartFourP.eval (restartFourCoreRoot d q i) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) = 1 := by
    simpa [R, restartFourDelta, Lagrange.nodal, eval_mul, eval_sub,
      eval_X, eval_C] using hlag
  have hmul (i : Fin 6) :=
    restartFour_weightP_mul_evalP_eq (a := a) hfactor i
  simp [restartFourEmbeddedWeightP, restartFourSelectedSpectrum,
    Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ] at hlag'
  rw [show restartFourWeightP d q a 0 *
      restartFourP.eval (restartFourCoreRoot d q 0) ^ 2 =
        (restartFourWeightP d q a 0 *
          restartFourP.eval (restartFourCoreRoot d q 0)) *
            restartFourP.eval (restartFourCoreRoot d q 0) by ring,
    hmul 0]
  rw [show restartFourWeightP d q a 1 *
      restartFourP.eval (restartFourCoreRoot d q 1) ^ 2 =
        (restartFourWeightP d q a 1 *
          restartFourP.eval (restartFourCoreRoot d q 1)) *
            restartFourP.eval (restartFourCoreRoot d q 1) by ring,
    hmul 1]
  rw [show restartFourWeightP d q a 2 *
      restartFourP.eval (restartFourCoreRoot d q 2) ^ 2 =
        (restartFourWeightP d q a 2 *
          restartFourP.eval (restartFourCoreRoot d q 2)) *
            restartFourP.eval (restartFourCoreRoot d q 2) by ring,
    hmul 2]
  rw [show restartFourWeightP d q a 3 *
      restartFourP.eval (restartFourCoreRoot d q 3) ^ 2 =
        (restartFourWeightP d q a 3 *
          restartFourP.eval (restartFourCoreRoot d q 3)) *
            restartFourP.eval (restartFourCoreRoot d q 3) by ring,
    hmul 3]
  rw [show restartFourWeightP d q a 4 *
      restartFourP.eval (restartFourCoreRoot d q 4) ^ 2 =
        (restartFourWeightP d q a 4 *
          restartFourP.eval (restartFourCoreRoot d q 4)) *
            restartFourP.eval (restartFourCoreRoot d q 4) by ring,
    hmul 4]
  rw [show restartFourWeightP d q a 5 *
      restartFourP.eval (restartFourCoreRoot d q 5) ^ 2 =
        (restartFourWeightP d q a 5 *
          restartFourP.eval (restartFourCoreRoot d q 5)) *
            restartFourP.eval (restartFourCoreRoot d q 5) by ring,
    hmul 5]
  linear_combination restartFourC * hlag'

theorem restartFourEmbeddedWeightQ_monicEnergy_eq_C
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q)) :
    ∑ i : Fin 8, restartFourEmbeddedWeightQ d q a i *
        (restartFourQ q).eval (restartFourSelectedSpectrum d q i) ^ 2 =
      restartFourC := by
  let R : Polynomial ℝ := (X - C a) * restartFourQ q
  have hRmonic : IsMonicOfDegree R 5 := by
    exact (isMonicOfDegree_X_sub_one a).mul
      (restartFourQ_isMonicOfDegree q)
  have hlag := sum_eval_div_nodal_derivative_eq_one
    (restartFourCoreRoot d q) hcore hRmonic.monic hRmonic.natDegree_eq
  have hlag' :
      (∑ i : Fin 6,
        (restartFourCoreRoot d q i - a) *
            (restartFourQ q).eval (restartFourCoreRoot d q i) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i)) = 1 := by
    simpa [R, restartFourDelta, Lagrange.nodal, eval_mul, eval_sub,
      eval_X, eval_C] using hlag
  have hmul (i : Fin 6) :=
    restartFour_weightQ_mul_evalQ_eq (a := a) hfactor i
  simp [restartFourEmbeddedWeightQ, restartFourSelectedSpectrum,
    Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ] at hlag'
  rw [show restartFourWeightQ d q a 0 *
      (restartFourQ q).eval (restartFourCoreRoot d q 0) ^ 2 =
        (restartFourWeightQ d q a 0 *
          (restartFourQ q).eval (restartFourCoreRoot d q 0)) *
            (restartFourQ q).eval (restartFourCoreRoot d q 0) by ring,
    hmul 0]
  rw [show restartFourWeightQ d q a 1 *
      (restartFourQ q).eval (restartFourCoreRoot d q 1) ^ 2 =
        (restartFourWeightQ d q a 1 *
          (restartFourQ q).eval (restartFourCoreRoot d q 1)) *
            (restartFourQ q).eval (restartFourCoreRoot d q 1) by ring,
    hmul 1]
  rw [show restartFourWeightQ d q a 2 *
      (restartFourQ q).eval (restartFourCoreRoot d q 2) ^ 2 =
        (restartFourWeightQ d q a 2 *
          (restartFourQ q).eval (restartFourCoreRoot d q 2)) *
            (restartFourQ q).eval (restartFourCoreRoot d q 2) by ring,
    hmul 2]
  rw [show restartFourWeightQ d q a 3 *
      (restartFourQ q).eval (restartFourCoreRoot d q 3) ^ 2 =
        (restartFourWeightQ d q a 3 *
          (restartFourQ q).eval (restartFourCoreRoot d q 3)) *
            (restartFourQ q).eval (restartFourCoreRoot d q 3) by ring,
    hmul 3]
  rw [show restartFourWeightQ d q a 4 *
      (restartFourQ q).eval (restartFourCoreRoot d q 4) ^ 2 =
        (restartFourWeightQ d q a 4 *
          (restartFourQ q).eval (restartFourCoreRoot d q 4)) *
            (restartFourQ q).eval (restartFourCoreRoot d q 4) by ring,
    hmul 4]
  rw [show restartFourWeightQ d q a 5 *
      (restartFourQ q).eval (restartFourCoreRoot d q 5) ^ 2 =
        (restartFourWeightQ d q a 5 *
          (restartFourQ q).eval (restartFourCoreRoot d q 5)) *
            (restartFourQ q).eval (restartFourCoreRoot d q 5) by ring,
    hmul 5]
  linear_combination restartFourC * hlag'

theorem restartFourWeightP_residualNumerator_eq_weightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (i : Fin 6) :
    restartFourWeightP d q a i *
          restartFourP.eval (restartFourCoreRoot d q i) ^ 2 /
        restartFourC =
      restartFourWeightQ d q a i := by
  let xi := restartFourCoreRoot d q i
  let pv := restartFourP.eval xi
  let qv := (restartFourQ q).eval xi
  let den := (restartFourDelta d q).derivative.eval xi
  have hpq : pv * qv = restartFourC := by
    simpa [pv, qv, xi] using restartFour_coreRoot_product_eq_C hfactor i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  change (((xi - a) * qv / den) * pv ^ 2) / restartFourC =
    (xi - a) * pv / den
  simp only [div_eq_mul_inv]
  calc
    ((xi - a) * qv * den⁻¹ * pv ^ 2) * restartFourC⁻¹ =
        (xi - a) * pv * den⁻¹ * ((pv * qv) * restartFourC⁻¹) := by
          ring
    _ = (xi - a) * pv * den⁻¹ := by rw [hpq]; field_simp

theorem restartFourWeightQ_residualNumerator_eq_weightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (i : Fin 6) :
    restartFourWeightQ d q a i *
          (restartFourQ q).eval (restartFourCoreRoot d q i) ^ 2 /
        restartFourC =
      restartFourWeightP d q a i := by
  let xi := restartFourCoreRoot d q i
  let pv := restartFourP.eval xi
  let qv := (restartFourQ q).eval xi
  let den := (restartFourDelta d q).derivative.eval xi
  have hpq : pv * qv = restartFourC := by
    simpa [pv, qv, xi] using restartFour_coreRoot_product_eq_C hfactor i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  change (((xi - a) * pv / den) * qv ^ 2) / restartFourC =
    (xi - a) * qv / den
  simp only [div_eq_mul_inv]
  calc
    ((xi - a) * pv * den⁻¹ * qv ^ 2) * restartFourC⁻¹ =
        (xi - a) * qv * den⁻¹ * ((pv * qv) * restartFourC⁻¹) := by
          ring
    _ = (xi - a) * qv * den⁻¹ := by rw [hpq]; field_simp

theorem restartFourCanonicalResidualEnergy_embeddedWeightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0) :
    canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a) =
      (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC := by
  have hcanonical :=
    restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdet
  have heval (i : Fin 8) :
      (canonicalResidualPolynomial 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a)).eval
          (restartFourSelectedSpectrum d q i) =
        (restartFourP.eval 0)⁻¹ *
          restartFourP.eval (restartFourSelectedSpectrum d q i) := by
    unfold canonicalResidualPolynomial
    rw [← hcanonical]
    simp
  unfold canonicalResidualEnergy
  simp_rw [heval]
  calc
    (∑ i : Fin 8, restartFourEmbeddedWeightP d q a i *
        ((restartFourP.eval 0)⁻¹ *
          restartFourP.eval (restartFourSelectedSpectrum d q i)) ^ 2) =
      (restartFourP.eval 0)⁻¹ ^ 2 *
        ∑ i : Fin 8, restartFourEmbeddedWeightP d q a i *
          restartFourP.eval (restartFourSelectedSpectrum d q i) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            ring
    _ = (restartFourP.eval 0)⁻¹ ^ 2 * restartFourC := by
      rw [restartFourEmbeddedWeightP_monicEnergy_eq_C hfactor hcore]

theorem restartFourCanonicalResidualEnergy_embeddedWeightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0) :
    canonicalResidualEnergy 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightQ d q a) =
      ((restartFourQ q).eval 0)⁻¹ ^ 2 * restartFourC := by
  have hcanonical :=
    restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdet
  have heval (i : Fin 8) :
      (canonicalResidualPolynomial 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightQ d q a)).eval
          (restartFourSelectedSpectrum d q i) =
        ((restartFourQ q).eval 0)⁻¹ *
          (restartFourQ q).eval (restartFourSelectedSpectrum d q i) := by
    unfold canonicalResidualPolynomial
    rw [← hcanonical]
    simp
  unfold canonicalResidualEnergy
  simp_rw [heval]
  calc
    (∑ i : Fin 8, restartFourEmbeddedWeightQ d q a i *
        (((restartFourQ q).eval 0)⁻¹ *
          (restartFourQ q).eval (restartFourSelectedSpectrum d q i)) ^ 2) =
      ((restartFourQ q).eval 0)⁻¹ ^ 2 *
        ∑ i : Fin 8, restartFourEmbeddedWeightQ d q a i *
          (restartFourQ q).eval (restartFourSelectedSpectrum d q i) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _hi
            ring
    _ = ((restartFourQ q).eval 0)⁻¹ ^ 2 * restartFourC := by
      rw [restartFourEmbeddedWeightQ_monicEnergy_eq_C hfactor hcore]

theorem restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hzero : restartFourP.eval 0 ≠ 0) :
    generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a) =
      restartFourEmbeddedWeightQ d q a := by
  have hcanonical :=
    restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdet
  have heval (i : Fin 8) :
      (canonicalResidualPolynomial 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a)).eval
          (restartFourSelectedSpectrum d q i) =
        (restartFourP.eval 0)⁻¹ *
          restartFourP.eval (restartFourSelectedSpectrum d q i) := by
    unfold canonicalResidualPolynomial
    rw [← hcanonical]
    simp
  have henergy := restartFourCanonicalResidualEnergy_embeddedWeightP
    hfactor hcore hdet
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hscale (z p : ℝ) :
      z * ((restartFourP.eval 0)⁻¹ * p) ^ 2 /
          ((restartFourP.eval 0)⁻¹ ^ 2 * restartFourC) =
        z * p ^ 2 / restartFourC := by
    field_simp [hzero, hC]
    <;> ring
  funext i
  unfold generalSquaredWeightMap
  rw [heval i, henergy, hscale]
  fin_cases i
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightP_residualNumerator_eq_weightQ
        (a := a) hfactor (0 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightP_residualNumerator_eq_weightQ
        (a := a) hfactor (1 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightP_residualNumerator_eq_weightQ
        (a := a) hfactor (2 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightP_residualNumerator_eq_weightQ
        (a := a) hfactor (3 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightP_residualNumerator_eq_weightQ
        (a := a) hfactor (4 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightP_residualNumerator_eq_weightQ
        (a := a) hfactor (5 : Fin 6)
  · simp [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ]
  · simp [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ]

theorem restartFourSquaredWeightMap_embeddedWeightQ_eq_weightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hzero : (restartFourQ q).eval 0 ≠ 0) :
    generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightQ d q a) =
      restartFourEmbeddedWeightP d q a := by
  have hcanonical :=
    restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ
      hfactor hcore hdet
  have heval (i : Fin 8) :
      (canonicalResidualPolynomial 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightQ d q a)).eval
          (restartFourSelectedSpectrum d q i) =
        ((restartFourQ q).eval 0)⁻¹ *
          (restartFourQ q).eval (restartFourSelectedSpectrum d q i) := by
    unfold canonicalResidualPolynomial
    rw [← hcanonical]
    simp
  have henergy := restartFourCanonicalResidualEnergy_embeddedWeightQ
    hfactor hcore hdet
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hscale (z p : ℝ) :
      z * (((restartFourQ q).eval 0)⁻¹ * p) ^ 2 /
          (((restartFourQ q).eval 0)⁻¹ ^ 2 * restartFourC) =
        z * p ^ 2 / restartFourC := by
    field_simp [hzero, hC]
    <;> ring
  funext i
  unfold generalSquaredWeightMap
  rw [heval i, henergy, hscale]
  fin_cases i
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightQ_residualNumerator_eq_weightP
        (a := a) hfactor (0 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightQ_residualNumerator_eq_weightP
        (a := a) hfactor (1 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightQ_residualNumerator_eq_weightP
        (a := a) hfactor (2 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightQ_residualNumerator_eq_weightP
        (a := a) hfactor (3 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightQ_residualNumerator_eq_weightP
        (a := a) hfactor (4 : Fin 6)
  · simpa [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ,
      restartFourSelectedSpectrum] using
      restartFourWeightQ_residualNumerator_eq_weightP
        (a := a) hfactor (5 : Fin 6)
  · simp [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ]
  · simp [restartFourEmbeddedWeightP, restartFourEmbeddedWeightQ]

theorem restartFourSelectedSquaredWeightReturn_embeddedWeightP
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hzeroP : restartFourP.eval 0 ≠ 0)
    (hzeroQ : (restartFourQ q).eval 0 ≠ 0) :
    restartFourSelectedSquaredWeightReturn d q
        (restartFourEmbeddedWeightP d q a) =
      restartFourEmbeddedWeightP d q a := by
  unfold restartFourSelectedSquaredWeightReturn
  rw [restartFourSquaredWeightMap_embeddedWeightP_eq_weightQ
      hfactor hcore hdetP hzeroP,
    restartFourSquaredWeightMap_embeddedWeightQ_eq_weightP
      hfactor hcore hdetQ hzeroQ]

end

end ProofProject
