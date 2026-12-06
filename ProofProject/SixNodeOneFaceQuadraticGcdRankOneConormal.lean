module

public import ProofProject.SixNodeOneFaceRankTwoRegularSquare
public import ProofProject.SixNodeCollisionRegularShear
public import ProofProject.SixNodeFixedCycleSigns

@[expose] public section


/-!
# One-face quadratic-gcd rank-one conormal

The pure incoming-cubic slice of the signed one-face `(P,K,x)` chart has
the same rank-one affine conormal as the positive chart.  This boundary
version uses only the explicitly supplied regular denominators.  It yields
nonzero first derivatives for each of the two current moving normals.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- The six-node nodal polynomial is nonnegative on the closed lower root
gap.  This endpoint form is the boundary counterpart of the strict open-gap
sign lemma. -/
theorem sixNodeNodalPolynomial_nonneg_on_one_two
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {x : ℝ} (hx : x ∈ Set.Icc (lam 1) (lam 2)) :
    0 ≤ (sixNodeNodalPolynomial lam).eval x := by
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hx₁.eq_or_lt with rfl | hx₁
  · rw [sixNodeNodalPolynomial_eval_node]
  rcases hx₂.eq_or_lt with rfl | hx₂
  · rw [sixNodeNodalPolynomial_eval_node]
  exact (sixNodeNodalPolynomial_pos_on_one_two hord ⟨hx₁, hx₂⟩).le

/-- The six-node nodal polynomial is nonnegative on the closed upper root
gap. -/
theorem sixNodeNodalPolynomial_nonneg_on_three_four
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {x : ℝ} (hx : x ∈ Set.Icc (lam 3) (lam 4)) :
    0 ≤ (sixNodeNodalPolynomial lam).eval x := by
  rcases hx with ⟨hx₃, hx₄⟩
  rcases hx₃.eq_or_lt with rfl | hx₃
  · rw [sixNodeNodalPolynomial_eval_node]
  rcases hx₄.eq_or_lt with rfl | hx₄
  · rw [sixNodeNodalPolynomial_eval_node]
  exact (sixNodeNodalPolynomial_pos_on_three_four hord ⟨hx₃, hx₄⟩).le

/-- A quadratic common factor forces a nonzero actual affine-normal
variation along a pure incoming-cubic retained direction. -/
theorem exists_sixNodeOneFaceFactorNormalOnCubicMap_ne_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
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
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ p : SixNodeCubicCoefficientVariation,
      sixNodeOneFaceFactorNormalOnCubicMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed p ≠ 0 := by
  let Uc := sixNodeOneFaceFactorNormalOnCubicMap
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let N := sixNodeCubicFactorizationNormalMap
    (sixNodeCanonicalCubic lam base)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
  let T : LinearMap.ker Uc →ₗ[ℝ] LinearMap.ker N :=
    { toFun := fun p ↦ ⟨p.1, by
        have hp0 : sixNodeOneFaceFactorNormalOnCubicMap
            hlam hap hbaseAlpha hsum hdet henergy hfixed p.1 = 0 := by
          simpa [Uc] using LinearMap.mem_ker.mp p.2
        have hmem :=
          sixNodeOneFaceFactorNormalOnCubicMap_kernel_to_factorizationKernel
            hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext
              hfixed p.1 hp0
        simpa [N] using hmem⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c p
        apply Subtype.ext
        rfl }
  have hT : Function.Injective T := by
    intro p q hpq
    apply Subtype.ext
    simpa [T] using congrArg Subtype.val hpq
  have hNdomain : Module.finrank ℝ SixNodeCubicCoefficientVariation = 3 := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 3)]
    simp
  have hNrank : Module.finrank ℝ (LinearMap.range N) = 1 := by
    simpa [N] using
      finrank_range_sixNodeCubicFactorizationNormalMap_of_quadratic_gcd
        (sixNodeCanonicalCubic_isMonicOfDegree lam base)
          hG hA hB hPA hQB hcoprime
  have hNker : Module.finrank ℝ (LinearMap.ker N) = 2 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker N
    rw [hNrank, hNdomain] at hnull
    omega
  have hUckerLe : Module.finrank ℝ (LinearMap.ker Uc) ≤ 2 := by
    have hle := T.finrank_le_finrank_of_injective hT
    simpa [hNker] using hle
  have hUcnull := LinearMap.finrank_range_add_finrank_ker Uc
  rw [hNdomain] at hUcnull
  have hUcrangePos : 0 < Module.finrank ℝ (LinearMap.range Uc) := by
    omega
  by_contra hnone
  push_neg at hnone
  have hzero : Uc = 0 := by
    apply LinearMap.ext
    intro p
    exact hnone p
  have hrange : LinearMap.range Uc = ⊥ := LinearMap.range_eq_bot.mpr hzero
  rw [hrange] at hUcrangePos
  simp at hUcrangePos

/-- On a pure cubic retained direction, the current affine normal and the
one-step recovered-quadratic remainder obey the rank-one conormal identity. -/
theorem sixNode_oneFacePureCubicNormal_add_remainder_eq_commonFactor
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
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
    (hG : G.IsMonicOfDegree 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (p : SixNodeCubicCoefficientVariation) :
    let z := sixNodeOneFacePKCubicTangentLift
      hlam hap hbaseAlpha hsum hdet henergy hfixed p
    let K := sixNodeExplicitRecoveredQuadratic lam base
    let u := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) base z.1
    let eta := (fderiv ℝ (fun w ↦
      threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) z.1
    let R := sixNodeFactorRemainder K (sixNodeNodalPolynomial lam * u)
    Polynomial.C (threeStepWeightEnergy lam base) * u + R =
      Polynomial.C eta * (K - G) := by
  dsimp only
  let z := sixNodeOneFacePKCubicTangentLift
    hlam hap hbaseAlpha hsum hdet henergy hfixed p
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let D := sixNodeNodalPolynomial lam
  let H := threeStepWeightEnergy lam base
  let p' := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base z.1
  let q := sixNodeCubicDirectionalVariation
    (fun w ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
      base z.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun w ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam w)) base z.1
  let u := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base z.1
  let eta := (fderiv ℝ (fun w ↦
    threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) z.1
  let R := sixNodeFactorRemainder K (D * u)
  have hKmono : K.IsMonicOfDegree 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hdKzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base z.1 = 0 := by
    simpa [z] using
      sixNodeOneFacePKCubicTangentLift_recoveredVariation
        hlam hap hbaseAlpha hsum hdet henergy hfixed p
  have hfactorRaw := sixNode_fixedSheet_factor_directional_identity_of_regular
    (z := z.1) hlam hdet henergy hdetNext henergyNext hfixed
  have hfactor : K * (p' * Q + P * q) =
      D * u + Polynomial.C eta * K + Polynomial.C H * k₁ := by
    rw [hdKzero] at hfactorRaw
    simp only [zero_add, mul_zero] at hfactorRaw
    simpa [K, P, Q, D, H, p', q, k₁, u, eta] using hfactorRaw
  have hremRaw :=
    (sixNode_quadraticVariation_tangentPhase_relations_of_regular
      (z := z.1) hlam hdet henergy hdetNext henergyNext hfixed).1
  have hrem' : R = Polynomial.C H *
      (sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) base z.1 -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam)
          (threeStepWeightMap lam base)
          ((fderiv ℝ (threeStepWeightMap lam) base) z.1)) := by
    simpa [R, K, D, u, z,
      sixNodeTangentOrbitQuadraticVariation,
      sixNodeTangentOrbitNormalVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit]
      using hremRaw
  have hk₁chain := sixNode_quadraticVariation_regular_tangentStep
    (z := z.1) hlam hdet henergy hdetNext henergyNext
  rw [← hk₁chain, hdKzero] at hrem'
  have hrem : R = -(Polynomial.C H * k₁) := by
    change R = -(Polynomial.C H * k₁)
    simpa [k₁] using hrem'
  have hGleft : G ∣ K * (p' * Q + P * q) := by
    refine ⟨K * (p' * B + A * q), ?_⟩
    rw [show P = G * A by simpa [P] using hPA,
      show Q = G * B by simpa [Q] using hQB]
    ring
  have hGfixed : G ∣ D + Polynomial.C H := by
    refine ⟨G * A * B, ?_⟩
    calc
      D + Polynomial.C H = P * Q := by
        simpa [D, H, P, Q] using hfixed.symm
      _ = G * (G * A * B) := by
        rw [show P = G * A by simpa [P] using hPA,
          show Q = G * B by simpa [Q] using hQB]
        ring
  obtain ⟨L, hL⟩ := hGleft
  obtain ⟨M, hM⟩ := hGfixed
  have hGscaled : G ∣
      Polynomial.C eta * K - Polynomial.C H * u - R := by
    refine ⟨L - M * u, ?_⟩
    calc
      Polynomial.C eta * K - Polynomial.C H * u - R =
          K * (p' * Q + P * q) - (D + Polynomial.C H) * u := by
        rw [hfactor, hrem]
        ring
      _ = G * L - (G * M) * u := by rw [hL, hM]
      _ = G * (L - M * u) := by ring
  have huDeg : u.natDegree ≤ 1 :=
    sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _
  have hRDeg : R.natDegree ≤ 1 := by
    simpa [R] using sixNodeFactorRemainder_natDegree_le_one
      (F := D * u) hKmono
  have hscaledDeg :
      (Polynomial.C eta * K - Polynomial.C H * u - R).natDegree ≤ 2 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · exact (Polynomial.natDegree_C_mul_le eta K).trans
          hKmono.natDegree_eq.le
      · exact (Polynomial.natDegree_C_mul_le H u).trans
          (huDeg.trans (by norm_num))
    · exact hRDeg.trans (by norm_num)
  have hform :=
    Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      hG.monic hGscaled (by simpa [hG.natDegree_eq] using hscaledDeg)
  have hKcoeff : K.coeff 2 = 1 := by
    rw [← hKmono.natDegree_eq]
    exact hKmono.monic.coeff_natDegree
  have hGcoeff : G.coeff 2 = 1 := by
    rw [← hG.natDegree_eq]
    exact hG.monic.coeff_natDegree
  have hucoeff : u.coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (huDeg.trans_lt (by norm_num))
  have hRcoeff : R.coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hRDeg.trans_lt (by norm_num))
  have hleading :
      (Polynomial.C eta * K - Polynomial.C H * u - R).leadingCoeff = eta := by
    have hc := congrArg (fun F : Polynomial ℝ ↦ F.coeff 2) hform
    have hc' : eta =
        (Polynomial.C eta * K - Polynomial.C H * u - R).leadingCoeff := by
      simpa [Polynomial.coeff_C_mul, hKcoeff, hGcoeff, hucoeff, hRcoeff]
        using hc
    exact hc'.symm
  rw [hleading] at hform
  change Polynomial.C H * u + R = Polynomial.C eta * (K - G)
  linear_combination -hform

/-- Neither recovered-root evaluation of the one-face rank-one conormal
vanishes.  The returned vectors are normalized independently at the lower
and upper roots. -/
theorem
    exists_sixNodeOneFaceFactorNormalEvaluationTangentMap_normalized_vectors_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbaseNonneg : ∀ i, 0 ≤ base i)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Set.Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Set.Icc (lam 3) (lam 4))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ lowerVector upperVector : sixNodeOneFaceRetainedTangent alpha,
      sixNodeOneFaceFactorNormalEvaluationTangentMap
          lam base alpha rho sigma lowerVector 0 = 1 ∧
        sixNodeOneFaceFactorNormalEvaluationTangentMap
          lam base alpha rho sigma upperVector 1 = 1 := by
  let Uc := sixNodeOneFaceFactorNormalOnCubicMap
    hord.injective hap hbaseAlpha hsum hdet henergy hfixed
  obtain ⟨p, hp⟩ :=
    exists_sixNodeOneFaceFactorNormalOnCubicMap_ne_of_quadraticGcd
      hord.injective hap hbaseAlpha hsum hdet henergy hdetNext henergyNext
        hfixed hG hA hB hPA hQB hcoprime
  let z := sixNodeOneFacePKCubicTangentLift
    hord.injective hap hbaseAlpha hsum hdet henergy hfixed p
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let D := sixNodeNodalPolynomial lam
  let H := threeStepWeightEnergy lam base
  let u := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base z.1
  let eta := (fderiv ℝ (fun w ↦
    threeStepWeightEnergy lam (threeStepWeightMap lam w)) base) z.1
  let R := sixNodeFactorRemainder K (D * u)
  have hHpos : 0 < H := by
    have hn : 0 ≤ threeStepWeightEnergy lam base := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hbaseNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn henergy.symm
  have hKmono : K.IsMonicOfDegree 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hord.injective hdet henergy
  have hrelation : Polynomial.C H * u + R =
      Polynomial.C eta * (K - G) := by
    simpa [z, K, D, H, u, eta, R] using
      sixNode_oneFacePureCubicNormal_add_remainder_eq_commonFactor
        hord.injective hap hbaseAlpha hsum hdet henergy hdetNext
          henergyNext hfixed hG hPA hQB p
  have huDeg : u.natDegree ≤ 1 :=
    sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _
  have hune : u ≠ 0 := by
    intro hu
    apply hp
    funext j
    have hj := congrArg (fun F : Polynomial ℝ ↦ F.coeff (j : ℕ)) hu
    fin_cases j <;>
      simpa [u, z, Uc, sixNodeOneFaceFactorNormalOnCubicMap,
        sixNodeOneFaceFactorNormalCoefficientTangentMap,
        sixNodeAffinePolynomialDirectionalVariation] using hj
  have hKrho : K.eval rho = 0 := by
    rw [show K = _ by simpa [K] using hK]
    simp
  have hKsigma : K.eval sigma = 0 := by
    rw [show K = _ by simpa [K] using hK]
    simp
  have hRrho : R.eval rho = D.eval rho * u.eval rho := by
    simpa [R] using sixNodeFactorRemainder_eval_of_root
      (F := D * u) hKrho
  have hRsigma : R.eval sigma = D.eval sigma * u.eval sigma := by
    simpa [R] using sixNodeFactorRemainder_eval_of_root
      (F := D * u) hKsigma
  have hDrho : 0 ≤ D.eval rho := by
    simpa [D] using sixNodeNodalPolynomial_nonneg_on_one_two hord hrho
  have hDsigma : 0 ≤ D.eval sigma := by
    simpa [D] using sixNodeNodalPolynomial_nonneg_on_three_four hord hsigma
  have hGrho : G.eval rho ≠ 0 := by
    intro hzero
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hfixed
    rw [hPA, hQB] at he
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      at he
    rw [hzero] at he
    simp only [zero_mul, mul_zero] at he
    change 0 = D.eval rho + H at he
    linarith
  have hGsigma : G.eval sigma ≠ 0 := by
    intro hzero
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval sigma) hfixed
    rw [hPA, hQB] at he
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
      at he
    rw [hzero] at he
    simp only [zero_mul, mul_zero] at he
    change 0 = D.eval sigma + H at he
    linarith
  have heta : eta ≠ 0 := by
    intro heta0
    have heRho := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hrelation
    have heSigma := congrArg (fun F : Polynomial ℝ ↦ F.eval sigma) hrelation
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub] at heRho heSigma
    rw [heta0, hKrho, hRrho] at heRho
    rw [heta0, hKsigma, hRsigma] at heSigma
    simp only [zero_mul] at heRho heSigma
    have huRho : u.eval rho = 0 := by
      have hsumNe : H + D.eval rho ≠ 0 := by positivity
      apply mul_left_cancel₀ hsumNe
      nlinarith
    have huSigma : u.eval sigma = 0 := by
      have hsumNe : H + D.eval sigma ≠ 0 := by positivity
      apply mul_left_cancel₀ hsumNe
      nlinarith
    have hrs : rho < sigma :=
      hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
    have hzero := affinePolynomial_eq_of_two_evals
      (R := u) huDeg
        (ne_of_lt hrs)
    rw [huRho, huSigma] at hzero
    exact hune (by simpa using hzero)
  have huRho : u.eval rho ≠ 0 := by
    intro hu0
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval rho) hrelation
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub] at he
    rw [hRrho, hu0, hKrho] at he
    simp only [mul_zero, add_zero, zero_sub] at he
    exact (mul_ne_zero heta (neg_ne_zero.mpr hGrho)) he.symm
  have huSigma : u.eval sigma ≠ 0 := by
    intro hu0
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval sigma) hrelation
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub] at he
    rw [hRsigma, hu0, hKsigma] at he
    simp only [mul_zero, add_zero, zero_sub] at he
    exact (mul_ne_zero heta (neg_ne_zero.mpr hGsigma)) he.symm
  let lowerValue :=
    sixNodeOneFaceFactorNormalEvaluationTangentMap
      lam base alpha rho sigma z 0
  let upperValue :=
    sixNodeOneFaceFactorNormalEvaluationTangentMap
      lam base alpha rho sigma z 1
  have hlowerEq : lowerValue = u.eval rho := by
    simp [lowerValue, u, z,
      sixNodeOneFaceFactorNormalEvaluationTangentMap,
      sixNodeOneFaceFactorNormalOnCubicMap,
      sixNodeOneFaceFactorNormalCoefficientTangentMap,
      sixNodeAffinePolynomialDirectionalVariation,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hupperEq : upperValue = u.eval sigma := by
    simp [upperValue, u, z,
      sixNodeOneFaceFactorNormalEvaluationTangentMap,
      sixNodeOneFaceFactorNormalOnCubicMap,
      sixNodeOneFaceFactorNormalCoefficientTangentMap,
      sixNodeAffinePolynomialDirectionalVariation,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hlowerNe : lowerValue ≠ 0 := by rw [hlowerEq]; exact huRho
  have hupperNe : upperValue ≠ 0 := by rw [hupperEq]; exact huSigma
  refine ⟨lowerValue⁻¹ • z, upperValue⁻¹ • z, ?_, ?_⟩
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    simpa only [lowerValue] using inv_mul_cancel₀ hlowerNe
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    simpa only [upperValue] using inv_mul_cancel₀ hupperNe

/-- Both one-face current moving normals are scalar submersions at a
quadratic common factor. -/
theorem fderiv_sixNodeOneFaceCurrentMovingNormals_ne_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbaseNonneg : ∀ i, 0 ≤ base i)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Set.Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Set.Icc (lam 3) (lam 4))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    fderiv ℝ
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ≠ 0 ∧
      fderiv ℝ
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
        (sixNodeOneFaceWeightChartOrigin alpha) ≠ 0 := by
  obtain ⟨lowerVector, upperVector, hlower, hupper⟩ :=
    exists_sixNodeOneFaceFactorNormalEvaluationTangentMap_normalized_vectors_of_quadraticGcd
      hord hbaseNonneg hbaseAlpha hap hsum hdet henergy hdetNext henergyNext
        hfixed hK hrho hsigma hG hA hB hPA hQB hcoprime
  have hrs : rho < sigma :=
    hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  have hlowerDeriv := fderiv_sixNodeOneFaceCurrentMovingNormals_apply
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hfixed hK hrs lowerVector
  have hupperDeriv := fderiv_sixNodeOneFaceCurrentMovingNormals_apply
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hfixed hK hrs upperVector
  constructor
  · intro hzero
    have happ := congrArg (fun L ↦ L (lowerVector, 0)) hzero
    rw [hlowerDeriv.1, hlower] at happ
    simpa using happ
  · intro hzero
    have happ := congrArg (fun L ↦ L (upperVector, 0)) hzero
    rw [hupperDeriv.2, hupper] at happ
    simpa using happ

end

end ProofProject
