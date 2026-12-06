module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankTwoRegularSquare
public import ProofProject.SixNodeFiveNodeFixedEndpointConormal
public import ProofProject.FiveNodeCompletionTransverseUnforced
public import ProofProject.CoprimeAevalDecomposition

@[expose] public section


/-!
# The degree-two common-factor conormal

At a quadratic common factor the abstract cubic factorisation obstruction
has rank one. The forward kernel comparison alone only says that the actual
retained affine-normal derivative has rank at least one. This file proves
the reverse comparison on the nonnegative two-face fixed sheet.

The key algebra is short. A factorisation-tangent incoming cubic variation
has a scalar split `Q*p + P*q₀ = eta₀`. Differentiated mass normalization
identifies `eta₀` with the actual energy variation. Subtracting the actual
differentiated factor identity gives

`K*P*(q-q₀) = D*u + C*k₁`.

Since `D=P*Q-C`, degree separation first gives `k₁=u`, and then
`K*(q-q₀)=Q*u`. The recovered quadratic `K` is coprime to `Q` because
`P*Q=C≠0` at both roots of `K`; hence `K | u`. But `u` is affine, so
`u=0`.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- On the nonnegative retained two-face, an incoming cubic variation in
the abstract factorisation tangent kernel has zero actual affine-normal
variation. -/
theorem
    sixNodeBoundaryFactorizationNormalKernel_to_retainedNormalKernel
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (hv : sixNodeBoundaryRetainedCubicVariationMap
        lam base gamma beta v ∈
      LinearMap.ker
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)))) :
    sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta v = 0 := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam base
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base v.1
  let q := sixNodeCubicDirectionalVariation
    (fun w ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
      base v.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun w ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam w)) base v.1
  let u := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base v.1
  let dH := (fderiv ℝ (fun w ↦ threeStepWeightEnergy lam w) base) v.1
  let eta := (fderiv ℝ (fun w ↦
    threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) v.1
  have hPmono : Polynomial.IsMonicOfDegree P 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQmono : Polynomial.IsMonicOfDegree Q 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)
  have hKmono : Polynomial.IsMonicOfDegree K 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hKfac : K =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) := by
    exact sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hdKzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base v.1 = 0 :=
    sixNodeBoundaryRetainedRecoveredQuadraticVariation_eq_zero
      hlam hgb hbaseGamma hbaseBeta hdet henergy v
  have hwNonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · simpa [hig, hbaseGamma]
    by_cases hib : i = beta
    · simpa [hib, hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have hHpos : 0 < C := by
    have hn : 0 ≤ threeStepWeightEnergy lam base := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hwNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn henergy.symm
  have hnextNonneg : ∀ i, 0 ≤ threeStepWeightMap lam base i :=
    fun i ↦ threeStepWeightMap_nonneg hwNonneg i
  have hHnextPos :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
    have hn : 0 ≤
        threeStepWeightEnergy lam (threeStepWeightMap lam base) := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hnextNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn henergyNext.symm
  have hzeroTangent : ∀ i, base i = 0 → v.1 i = 0 := by
    intro i hi
    by_cases hig : i = gamma
    · simpa [hig] using v.property.2.1
    by_cases hib : i = beta
    · simpa [hib] using v.property.2.2
    exact False.elim ((hbaseRetained i hig hib).ne' hi)
  have hetaEq : eta = dH := by
    exact sixNode_energyVariation_step_eq_of_regular_nonnegativeFixedSheet
      hlam hwNonneg hzeroTangent hsum v.property.1 hdet hHpos hdetNext
        hHnextPos hfixed
  have hv' : sixNodeBoundaryRetainedCubicVariationMap
        lam base gamma beta v ∈
      LinearMap.ker (sixNodeCubicFactorizationNormalMap P Q) := by
    simpa [P, Q] using hv
  rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff
    hPmono hQmono] at hv'
  obtain ⟨q₀, eta₀, hscalarRaw⟩ := hv'
  have hscalar : Q * p + P * q₀.1 = Polynomial.C eta₀ := by
    simpa [P, Q, p, sixNodeBoundaryRetainedCubicVariationMap] using
      hscalarRaw
  have hPne (i : Fin 6) : P.eval (lam i) ≠ 0 := by
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hzero
    rw [show (sixNodeCanonicalCubic lam base).eval (lam i) =
        P.eval (lam i) by rfl, hzero, zero_mul] at hprod
    exact henergy hprod.symm
  have hQne (i : Fin 6) : Q.eval (lam i) ≠ 0 := by
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hzero
    rw [show (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam base)).eval (lam i) =
        Q.eval (lam i) by rfl, hzero, mul_zero] at hprod
    exact henergy hprod.symm
  have hmass :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        Q.eval (lam i) = 1 := by
    simpa [K, Q] using sixNode_explicit_fixedSheet_mass_of_regular
      hlam hdet henergy hsum hfixed
  have hmassTangent :
      ∑ i : Fin 6, sixNodeNodalWeight lam i * K.eval (lam i) *
        p.eval (lam i) / P.eval (lam i) ^ 2 = dH / C ^ 2 := by
    have hterm (i : Fin 6) :
        sixNodeNodalWeight lam i * K.eval (lam i) *
              p.eval (lam i) / P.eval (lam i) ^ 2 =
            dH * base i / C ^ 2 - v.1 i / C := by
      have hrec := sixNode_explicit_recovery_directional_identity_of_regular
        (z := v.1) hlam hdet henergy i
      have hbaseRec := sixNode_explicit_recovery_identity_of_regular
        hlam hdet henergy i
      rw [hdKzero] at hrec
      simp only [Polynomial.eval_zero, mul_zero, add_zero] at hrec
      change v.1 i * P.eval (lam i) + base i * p.eval (lam i) =
        dH * sixNodeNodalWeight lam i * K.eval (lam i) at hrec
      change base i * P.eval (lam i) =
        C * sixNodeNodalWeight lam i * K.eval (lam i) at hbaseRec
      field_simp [hPne i, henergy]
      linear_combination
        P.eval (lam i) * (C * hrec - dH * hbaseRec) -
          C * p.eval (lam i) * hbaseRec
    simp_rw [hterm]
    calc
      (∑ i : Fin 6, (dH * base i / C ^ 2 - v.1 i / C)) =
          dH / C ^ 2 * (∑ i : Fin 6, base i) -
            (∑ i : Fin 6, v.1 i) / C := by
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        · rw [← Finset.sum_div]
      _ = dH / C ^ 2 := by rw [hsum, v.property.1]; ring
  have hmassIdentity := sixNode_scalarSplit_mass_identity hlam henergy
    (by rw [hKmono.natDegree_eq])
    (by
      by_cases hqzero : q₀.1 = 0
      · simp [hqzero]
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt hqzero).2
        (Polynomial.mem_degreeLT.mp q₀.2)
      omega)
    (by simpa [P, Q, C, D] using hfixed) hscalar
  have heta₀ : eta₀ = dH := by
    rw [hmassTangent, hmass] at hmassIdentity
    have hC : C ≠ 0 := by simpa [C] using henergy
    calc
      eta₀ = C ^ 2 * (dH / C ^ 2) := by simpa using hmassIdentity.symm
      _ = dH := by field_simp [hC]
  have hfactorRaw := sixNode_fixedSheet_factor_directional_identity_of_regular
    (z := v.1) hlam hdet henergy hdetNext henergyNext hfixed
  have hfactor : K * (Q * p + P * q) =
      D * u + Polynomial.C eta * K + Polynomial.C C * k₁ := by
    rw [hdKzero] at hfactorRaw
    simp only [Polynomial.C_0, zero_add, mul_zero] at hfactorRaw
    change K * (p * Q + P * q) =
      D * u + Polynomial.C eta * K + Polynomial.C C * k₁ at hfactorRaw
    linear_combination hfactorRaw
  have hmain : K * P * (q - q₀.1) =
      D * u + Polynomial.C C * k₁ := by
    have hfactor' := hfactor
    have hscalar' := hscalar
    rw [hetaEq] at hfactor'
    rw [heta₀] at hscalar'
    linear_combination hfactor' - K * hscalar'
  have hD : D = P * Q - Polynomial.C C := by
    apply (eq_sub_iff_add_eq).2
    simpa [D, P, Q, C] using hfixed.symm
  have hdivP :
      P * (K * (q - q₀.1) - Q * u) =
        Polynomial.C C * (k₁ - u) := by
    rw [hD] at hmain
    linear_combination hmain
  have hPk : P ∣ Polynomial.C C * (k₁ - u) := by
    refine ⟨K * (q - q₀.1) - Q * u, ?_⟩
    exact hdivP.symm
  have hCkuZero : Polynomial.C C * (k₁ - u) = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hPk
    rw [hPmono.natDegree_eq]
    have hk₁deg : k₁.natDegree ≤ 1 :=
      sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
    have hudeg : u.natDegree ≤ 1 :=
      sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _
    exact (Polynomial.natDegree_C_mul_le C (k₁ - u)).trans_lt
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le hk₁deg hudeg) |>.trans_lt (by omega))
  have hk₁u : k₁ = u := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hCkuZero).resolve_left
      (Polynomial.C_ne_zero.mpr henergy))
  have hKq : K * (q - q₀.1) = Q * u := by
    rw [hk₁u, sub_self, mul_zero] at hdivP
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hdivP).resolve_left hPmono.monic.ne_zero)
  have hKQ : IsCoprime K Q := by
    rw [hKfac]
    exact (isCoprime_X_sub_C_of_eval_ne_zero
      (lam gamma) Q (hQne gamma)).mul_left
        (isCoprime_X_sub_C_of_eval_ne_zero
          (lam beta) Q (hQne beta))
  have hKd : K ∣ u := by
    apply hKQ.dvd_of_dvd_mul_left
    refine ⟨q - q₀.1, ?_⟩
    exact hKq.symm
  have hu : u = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hKd
    rw [hKmono.natDegree_eq]
    exact (sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one
      _ _ _).trans_lt (by omega)
  funext j
  have hj := congrArg (fun R : Polynomial ℝ ↦ R.coeff (j : ℕ)) hu
  fin_cases j <;>
    simpa [u, sixNodeAffinePolynomialDirectionalVariation,
      sixNodeBoundaryRetainedNormalCoefficientMap] using hj

/-- At a quadratic common factor, every actual retained affine-normal
variation lies on the explicit conormal line `(eta / C) * (K - G)`, where
`eta` is the next-energy variation and `C` is the base energy.  This formula
is collision-safe: it follows directly from the differentiated factor
identity modulo `G`, without choosing either common root. -/
theorem sixNodeBoundaryRetainedNormalVariation_eq_nextEnergy_mul_sub_commonQuadratic
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) base v.1 =
      Polynomial.C
          (((fderiv ℝ (fun w ↦
              threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) v.1) /
            threeStepWeightEnergy lam base) *
        (sixNodeExplicitRecoveredQuadratic lam base - G) := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam base
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base v.1
  let q := sixNodeCubicDirectionalVariation
    (fun w ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
      base v.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun w ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam w)) base v.1
  let u := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base v.1
  let eta := (fderiv ℝ (fun w ↦
    threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) v.1
  let theta := eta / C
  have hKmono : Polynomial.IsMonicOfDegree K 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hKfac : K =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hdKzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base v.1 = 0 :=
    sixNodeBoundaryRetainedRecoveredQuadraticVariation_eq_zero
      hlam hgb hbaseGamma hbaseBeta hdet henergy v
  have hfactorRaw := sixNode_fixedSheet_factor_directional_identity_of_regular
    (z := v.1) hlam hdet henergy hdetNext henergyNext hfixed
  have hfactor : K * (Q * p + P * q) =
      D * u + Polynomial.C eta * K + Polynomial.C C * k₁ := by
    rw [hdKzero] at hfactorRaw
    simp only [zero_add, mul_zero] at hfactorRaw
    change K * (p * Q + P * q) =
      D * u + Polynomial.C eta * K + Polynomial.C C * k₁ at hfactorRaw
    linear_combination hfactorRaw
  have hKgamma : K.eval (lam gamma) = 0 := by
    rw [hKfac]
    simp
  have hKbeta : K.eval (lam beta) = 0 := by
    rw [hKfac]
    simp
  have hk₁gamma : k₁.eval (lam gamma) = 0 := by
    have he := congrArg (fun R : Polynomial ℝ ↦ R.eval (lam gamma)) hfactor
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at he
    rw [hKgamma, sixNodeNodalPolynomial_eval_node] at he
    simp only [mul_zero, zero_mul, zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_left henergy
  have hk₁beta : k₁.eval (lam beta) = 0 := by
    have he := congrArg (fun R : Polynomial ℝ ↦ R.eval (lam beta)) hfactor
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at he
    rw [hKbeta, sixNodeNodalPolynomial_eval_node] at he
    simp only [mul_zero, zero_mul, zero_add] at he
    exact (mul_eq_zero.mp he.symm).resolve_left henergy
  have hk₁zero : k₁ = 0 := by
    have hform := affinePolynomial_eq_of_two_evals
      (R := k₁)
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
      (hlam.ne hgb)
    rw [hk₁gamma, hk₁beta] at hform
    simpa using hform
  have hfactorZero : K * (Q * p + P * q) =
      D * u + Polynomial.C eta * K := by
    simpa [hk₁zero] using hfactor
  have hGdivLeft : G ∣ K * (Q * p + P * q) := by
    refine ⟨K * (B * p + A * q), ?_⟩
    change K * (Q * p + P * q) = G * (K * (B * p + A * q))
    rw [show Q = G * B by simpa [Q] using hQB,
      show P = G * A by simpa [P] using hPA]
    ring
  have hGdivDplus : G ∣ D + Polynomial.C C := by
    refine ⟨G * A * B, ?_⟩
    calc
      D + Polynomial.C C = P * Q := by
        simpa [P, Q, D, C] using hfixed.symm
      _ = G * (G * A * B) := by
        rw [show P = G * A by simpa [P] using hPA,
          show Q = G * B by simpa [Q] using hQB]
        ring
  obtain ⟨L, hL⟩ := hGdivLeft
  obtain ⟨M, hM⟩ := hGdivDplus
  have hGdivScaled : G ∣
      Polynomial.C eta * K - Polynomial.C C * u := by
    refine ⟨L - M * u, ?_⟩
    calc
      Polynomial.C eta * K - Polynomial.C C * u =
          K * (Q * p + P * q) - (D + Polynomial.C C) * u := by
        rw [hfactorZero]
        ring
      _ = G * L - (G * M) * u := by rw [hL, hM]
      _ = G * (L - M * u) := by ring
  have hCne : C ≠ 0 := by simpa [C] using henergy
  have hCunit : IsUnit (Polynomial.C C) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hCne)
  have hscaled :
      Polynomial.C eta * K - Polynomial.C C * u =
        Polynomial.C C * (Polynomial.C theta * K - u) := by
    have hscalar : C * theta = eta := by
      dsimp only [theta]
      field_simp [hCne]
    rw [← hscalar, map_mul]
    ring
  have hGdivProduct : G ∣
      Polynomial.C C * (Polynomial.C theta * K - u) := by
    rw [← hscaled]
    exact hGdivScaled
  have hGdiv : G ∣ Polynomial.C theta * K - u :=
    hCunit.dvd_mul_left.mp hGdivProduct
  have hudeg : u.natDegree ≤ 1 :=
    sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _
  have hRdeg : (Polynomial.C theta * K - u).natDegree ≤ 2 := by
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le
        ((Polynomial.natDegree_C_mul_le theta K).trans hKmono.natDegree_eq.le)
        (hudeg.trans (by norm_num)))
  have hform :=
    Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      hG.monic hGdiv (by simpa [hG.natDegree_eq] using hRdeg)
  have hKcoeff : K.coeff 2 = 1 := by
    rw [← hKmono.natDegree_eq]
    exact hKmono.monic.coeff_natDegree
  have hGcoeff : G.coeff 2 = 1 := by
    rw [← hG.natDegree_eq]
    exact hG.monic.coeff_natDegree
  have hucoeff : u.coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hudeg.trans_lt (by norm_num))
  have hleading : (Polynomial.C theta * K - u).leadingCoeff = theta := by
    have hc := congrArg (fun R : Polynomial ℝ ↦ R.coeff 2) hform
    have hc' : theta =
        (Polynomial.C theta * K - u).leadingCoeff := by
      simpa [Polynomial.coeff_C_mul, hKcoeff, hGcoeff, hucoeff] using hc
    exact hc'.symm
  rw [hleading] at hform
  have hresult : u = Polynomial.C theta * (K - G) := by
    linear_combination -hform
  simpa [u, K, theta, eta, C] using hresult

/-- On the nonnegative two-face, the actual retained affine-normal
map and the abstract cubic factorisation obstruction have exactly the same
rank. The incoming-cubic map is an isomorphism (both spaces have dimension
three), and the two kernel-comparison theorems identify the corresponding
kernels. -/
theorem
    finrank_range_sixNodeBoundaryRetainedNormalCoefficientMap_eq_factorizationNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    Module.finrank ℝ (LinearMap.range
        (sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta)) =
      Module.finrank ℝ (LinearMap.range
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam base)))) := by
  let Pin := sixNodeBoundaryRetainedCubicVariationMap
    lam base gamma beta
  let U := sixNodeBoundaryRetainedNormalCoefficientMap
    lam base gamma beta
  let N := sixNodeCubicFactorizationNormalMap
    (sixNodeCanonicalCubic lam base)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
  have hPinInjective : Function.Injective Pin :=
    sixNodeBoundaryRetainedCubicVariationMap_injective
      hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed
  have hRetainedDim : Module.finrank ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) = 3 :=
    sixNodeSignedEndpointRetainedTangent_finrank hgb hgp hbp
  have hCubicDim :
      Module.finrank ℝ SixNodeCubicCoefficientVariation = 3 := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 3)]
    simp
  have hPinSurjective : Function.Surjective Pin := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Pin) (hRetainedDim.trans hCubicDim.symm)).mp
    exact hPinInjective
  let T : LinearMap.ker U →ₗ[ℝ] LinearMap.ker N :=
    { toFun := fun v ↦ ⟨Pin v.1, by
        have hv0 : sixNodeBoundaryRetainedNormalCoefficientMap
            lam base gamma beta v.1 = 0 := by
          simpa [U] using LinearMap.mem_ker.mp v.2
        have hmem :=
          sixNodeBoundaryRetainedNormalKernel_to_factorizationNormalKernel
            hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
              hfixed v.1 hv0
        simpa [Pin, N] using hmem⟩
      map_add' := by
        intro v z
        apply Subtype.ext
        exact map_add Pin v.1 z.1
      map_smul' := by
        intro c v
        apply Subtype.ext
        exact map_smul Pin c v.1 }
  have hTInjective : Function.Injective T := by
    intro v z hvz
    apply Subtype.ext
    apply hPinInjective
    exact congrArg Subtype.val hvz
  have hTSurjective : Function.Surjective T := by
    intro p
    obtain ⟨v, hv⟩ := hPinSurjective p.1
    have hvN : sixNodeBoundaryRetainedCubicVariationMap
          lam base gamma beta v ∈
        LinearMap.ker
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base))) := by
      simpa [Pin, N, hv] using p.2
    have hvU : sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta v = 0 :=
      sixNodeBoundaryFactorizationNormalKernel_to_retainedNormalKernel
        hlam hgb hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
          hdetNext henergyNext hfixed v hvN
    let vU : LinearMap.ker U := ⟨v, by
      apply LinearMap.mem_ker.mpr
      simpa [U] using hvU⟩
    refine ⟨vU, ?_⟩
    apply Subtype.ext
    simpa [T, vU] using hv
  have hKerDim : Module.finrank ℝ (LinearMap.ker U) =
      Module.finrank ℝ (LinearMap.ker N) :=
    (LinearEquiv.ofBijective T ⟨hTInjective, hTSurjective⟩).finrank_eq
  have hUrankNullity := LinearMap.finrank_range_add_finrank_ker U
  have hNrankNullity := LinearMap.finrank_range_add_finrank_ker N
  rw [hRetainedDim] at hUrankNullity
  rw [hCubicDim] at hNrankNullity
  simpa [U, N] using (show
    Module.finrank ℝ (LinearMap.range U) =
      Module.finrank ℝ (LinearMap.range N) by omega)

/-- The actual retained affine normal has rank exactly one on the
degree-two common-factor locus. -/
theorem
    finrank_range_sixNodeBoundaryRetainedNormalCoefficientMap_of_quadratic_gcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hA : Polynomial.IsMonicOfDegree A 1)
    (hB : Polynomial.IsMonicOfDegree B 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Module.finrank ℝ (LinearMap.range
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta)) = 1 := by
  rw [finrank_range_sixNodeBoundaryRetainedNormalCoefficientMap_eq_factorizationNormal
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed]
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_quadratic_gcd
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
      hG hA hB hPA hQB hcoprime

/-- Although the two endpoint normal values are dependent on the
quadratic-gcd stratum, neither scalar conormal vanishes.  Each endpoint
functional can therefore be normalized separately for scalar Hadamard
division. -/
theorem
    exists_sixNodeBoundaryRetainedNormalEvaluationMap_normalized_vectors_of_quadratic_gcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hA : Polynomial.IsMonicOfDegree A 1)
    (hB : Polynomial.IsMonicOfDegree B 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ lowerVector upperVector :
        sixNodeSignedEndpointRetainedTangent gamma beta,
      sixNodeBoundaryRetainedNormalEvaluationMap
          lam base gamma beta lowerVector 0 = 1 ∧
        sixNodeBoundaryRetainedNormalEvaluationMap
          lam base gamma beta upperVector 1 = 1 := by
  let U := sixNodeBoundaryRetainedNormalCoefficientMap
    lam base gamma beta
  have hUrank : Module.finrank ℝ (LinearMap.range U) = 1 := by
    simpa [U] using
      finrank_range_sixNodeBoundaryRetainedNormalCoefficientMap_of_quadratic_gcd
        hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
          henergy hdetNext henergyNext hfixed hG hA hB hPA hQB hcoprime
  have hUne : U ≠ 0 := by
    intro hzero
    have hrange : LinearMap.range U = ⊥ :=
      LinearMap.range_eq_bot.mpr hzero
    rw [hrange] at hUrank
    simp at hUrank
  have hex : ∃ v : sixNodeSignedEndpointRetainedTangent gamma beta,
      U v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hUne
    ext v j
    have hv := congrFun (hnone v) j
    simpa using hv
  obtain ⟨v, hv⟩ := hex
  let eta := (fderiv ℝ (fun w ↦
    threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) v.1
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let u := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base v.1
  have hformula : u =
      Polynomial.C (eta / threeStepWeightEnergy lam base) * (K - G) := by
    simpa [u, eta, K] using
      sixNodeBoundaryRetainedNormalVariation_eq_nextEnergy_mul_sub_commonQuadratic
        hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
          hfixed hG hPA hQB v
  have heta : eta ≠ 0 := by
    intro heta0
    have hu : u = 0 := by simp [hformula, heta0]
    apply hv
    funext j
    have hj := congrArg (fun R : Polynomial ℝ ↦ R.coeff (j : ℕ)) hu
    fin_cases j <;>
      simpa [u, U, sixNodeAffinePolynomialDirectionalVariation,
        sixNodeBoundaryRetainedNormalCoefficientMap] using hj
  have hKfac : K =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) := by
    exact sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hKgamma : K.eval (lam gamma) = 0 := by rw [hKfac]; simp
  have hKbeta : K.eval (lam beta) = 0 := by rw [hKfac]; simp
  have hPne (i : Fin 6) :
      (sixNodeCanonicalCubic lam base).eval (lam i) ≠ 0 := by
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hzero
    rw [hzero, zero_mul] at hprod
    exact henergy hprod.symm
  have hGgamma : G.eval (lam gamma) ≠ 0 := by
    intro hzero
    apply hPne gamma
    rw [hPA, Polynomial.eval_mul, hzero, zero_mul]
  have hGbeta : G.eval (lam beta) ≠ 0 := by
    intro hzero
    apply hPne beta
    rw [hPA, Polynomial.eval_mul, hzero, zero_mul]
  have htheta : eta / threeStepWeightEnergy lam base ≠ 0 :=
    div_ne_zero heta henergy
  have hulower : u.eval (lam gamma) ≠ 0 := by
    rw [hformula, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, hKgamma]
    exact mul_ne_zero htheta (by simpa only [zero_sub] using
      (neg_ne_zero.mpr hGgamma))
  have huupper : u.eval (lam beta) ≠ 0 := by
    rw [hformula, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, hKbeta]
    exact mul_ne_zero htheta (by simpa only [zero_sub] using
      (neg_ne_zero.mpr hGbeta))
  have hevalLower :
      sixNodeBoundaryRetainedNormalEvaluationMap
          lam base gamma beta v 0 = u.eval (lam gamma) := by
    change sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 0 =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) base v.1).eval (lam gamma)
    rw [sixNodeBoundaryRetainedNormalCoefficientMap_polynomial]
    simp [sixNodeBoundaryRetainedNormalEvaluationMap]
  have hevalUpper :
      sixNodeBoundaryRetainedNormalEvaluationMap
          lam base gamma beta v 1 = u.eval (lam beta) := by
    change sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta v 1 =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) base v.1).eval (lam beta)
    rw [sixNodeBoundaryRetainedNormalCoefficientMap_polynomial]
    simp [sixNodeBoundaryRetainedNormalEvaluationMap]
  let lowerValue := sixNodeBoundaryRetainedNormalEvaluationMap
    lam base gamma beta v 0
  let upperValue := sixNodeBoundaryRetainedNormalEvaluationMap
    lam base gamma beta v 1
  have hlowerValue : lowerValue ≠ 0 := by
    rw [show lowerValue = sixNodeBoundaryRetainedNormalEvaluationMap
      lam base gamma beta v 0 by rfl, hevalLower]
    exact hulower
  have hupperValue : upperValue ≠ 0 := by
    rw [show upperValue = sixNodeBoundaryRetainedNormalEvaluationMap
      lam base gamma beta v 1 by rfl, hevalUpper]
    exact huupper
  refine ⟨lowerValue⁻¹ • v, upperValue⁻¹ • v, ?_, ?_⟩
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    simpa only [lowerValue] using inv_mul_cancel₀ hlowerValue
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    simpa only [upperValue] using inv_mul_cancel₀ hupperValue

/-- On the quadratic-gcd stratum, each of the two raw primary endpoint
normal germs is still a scalar submersion after restriction to the
horizontal retained face.  The two normal directions need not be
independent; the separately normalized vectors above are exactly what is
needed for the two scalar Hadamard divisions. -/
theorem
    sixNodeSignedEndpointRawPrimaryHorizontal_fderiv_ne_of_quadratic_gcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hA : Polynomial.IsMonicOfDegree A 1)
    (hB : Polynomial.IsMonicOfDegree B 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    fderiv ℝ
        (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
          sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (p, 0)) 0 ≠ 0 ∧
      fderiv ℝ
        (fun p : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ ↦
          sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (p, 0)) 0 ≠ 0 := by
  obtain ⟨lowerVector, upperVector, hlowerVector, hupperVector⟩ :=
    exists_sixNodeBoundaryRetainedNormalEvaluationMap_normalized_vectors_of_quadratic_gcd
      hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hG hA hB hPA hQB hcoprime
  have hlowerRaw :=
    fderiv_sixNodeSignedEndpointRawNormals_apply_retained
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder lowerVector
  have hupperRaw :=
    fderiv_sixNodeSignedEndpointRawNormals_apply_retained
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder upperVector
  have hlowerDiff : DifferentiableAt ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  have hupperDiff : DifferentiableAt ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).differentiableAt
  constructor
  · intro hzero
    have happ := congrArg
      (fun L ↦ L (lowerVector, (0 : ℝ))) hzero
    simp only [zero_apply] at happ
    rw [fderiv_horizontalFace_apply hlowerDiff] at happ
    change (fderiv ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0) (((lowerVector, 0), 0)) = 0 at happ
    rw [hlowerRaw.1, hlowerVector] at happ
    norm_num at happ
  · intro hzero
    have happ := congrArg
      (fun L ↦ L (upperVector, (0 : ℝ))) hzero
    simp only [zero_apply] at happ
    rw [fderiv_horizontalFace_apply hupperDiff] at happ
    change (fderiv ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0) (((upperVector, 0), 0)) = 0 at happ
    rw [hupperRaw.2.2.1, hupperVector] at happ
    norm_num at happ

end

end ProofProject
