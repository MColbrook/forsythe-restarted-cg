module

public import ProofProject.SixNodePositivePKStateChart
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankBridge

@[expose] public section


/-!
# The positive collision normal rank in collision-safe `(P,K)` coordinates

At a positive fixed sheet the differential of the incoming-cubic and
recovered-quadratic coefficients is an equivalence, even when the incoming
and outgoing cubics have a common factor.  Restricting its inverse to pure
incoming-cubic directions keeps the recovered quadratic fixed to first
order.  The exact factor-coordinate identity then compares the derivative
of the actual affine factor normal with the algebraic cubic-factorisation
normal map.

On the simple-common-root stratum the latter has rank two.  Consequently
the two actual affine-normal coefficients, and hence their evaluations at
any two distinct roots, are a submersion.  This is the linear-gcd input for
the all-positive proper-collision fixed-forward square.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

/-- First variation of the two coefficients of the actual affine factor
normal, restricted to the affine probability tangent. -/
def sixNodePositiveFactorNormalCoefficientTangentMap
    (lam base : Fin 6 → ℝ) :
    SixNodeProbabilityTangent →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := fun j ↦
    (fderiv ℝ (fun w ↦
      (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) base) z.1
  map_add' z v := by
    funext j
    exact map_add _ _ _
  map_smul' c z := by
    funext j
    exact map_smul _ _ _

/-- Embed a cubic coefficient variation as a pure incoming-cubic direction
in the collision-safe `(P,K)` coordinate space. -/
def sixNodePositivePKCubicInclusion :
    SixNodeCubicCoefficientVariation →ₗ[ℝ]
      SixNodePositivePKCoordinateSpace where
  toFun p := ((Polynomial.degreeLTEquiv ℝ 3) p, 0)
  map_add' p q := by simp
  map_smul' c p := by simp

/-- The unique probability tangent whose `(P,K)` differential is the pure
cubic direction `(p,0)`. -/
def sixNodePositivePKCubicTangentLift
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeCubicCoefficientVariation →ₗ[ℝ]
      SixNodeProbabilityTangent :=
  (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
      hlam hbase hsum hfixed).symm.toLinearMap.comp
    sixNodePositivePKCubicInclusion

theorem sixNodePositivePKCubicTangentLift_coordinates
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation) :
    sixNodePositivePKCoordinateFDeriv lam base
        (sixNodePositivePKCubicTangentLift
          hlam hbase hsum hfixed p) =
      sixNodePositivePKCubicInclusion p := by
  rw [← sixNodePositivePKCoordinateLinearEquiv_coe
    hlam hbase hsum hfixed]
  exact (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
    hlam hbase hsum hfixed).apply_symm_apply _

/-- The incoming-cubic directional variation of the pure cubic lift is the
prescribed polynomial. -/
theorem sixNodePositivePKCubicTangentLift_cubicVariation
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation) :
    sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam) base
        (sixNodePositivePKCubicTangentLift
          hlam hbase hsum hfixed p).1 = p.1 := by
  have hcoord := sixNodePositivePKCubicTangentLift_coordinates
    hlam hbase hsum hfixed p
  have hcoeff (j : Fin 3) :
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base)
          (sixNodePositivePKCubicTangentLift
            hlam hbase hsum hfixed p).1 =
        (Polynomial.degreeLTEquiv ℝ 3 p) j := by
    have hj := congrArg
      (fun y : SixNodePositivePKCoordinateSpace ↦ y.1 j) hcoord
    simpa [sixNodePositivePKCubicInclusion] using hj
  have h0 :
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 0) base)
          (sixNodePositivePKCubicTangentLift
            hlam hbase hsum hfixed p).1 = p.1.coeff 0 := by
    simpa [Polynomial.degreeLTEquiv] using hcoeff (0 : Fin 3)
  have h1 :
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 1) base)
          (sixNodePositivePKCubicTangentLift
            hlam hbase hsum hfixed p).1 = p.1.coeff 1 := by
    simpa [Polynomial.degreeLTEquiv] using hcoeff (1 : Fin 3)
  have h2 :
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 2) base)
          (sixNodePositivePKCubicTangentLift
            hlam hbase hsum hfixed p).1 = p.1.coeff 2 := by
    simpa [Polynomial.degreeLTEquiv] using hcoeff (2 : Fin 3)
  rw [sixNodeCubicDirectionalVariation, h0, h1, h2]
  exact (polynomial_eq_coeff_two_one_zero_of_natDegree_le_two
    (show p.1.natDegree ≤ 2 by
      by_cases hp : p.1 = 0
      · simp [hp]
      have hlt : p.1.natDegree < 3 :=
        (Polynomial.natDegree_lt_iff_degree_lt hp).2
          (Polynomial.mem_degreeLT.mp p.2)
      omega)).symm

/-- The recovered quadratic has zero first variation along the pure cubic
lift. -/
theorem sixNodePositivePKCubicTangentLift_recoveredVariation
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation) :
    sixNodeMonicQuadraticDirectionalVariation
        (sixNodeExplicitRecoveredQuadratic lam) base
        (sixNodePositivePKCubicTangentLift
          hlam hbase hsum hfixed p).1 = 0 := by
  have hcoord := sixNodePositivePKCubicTangentLift_coordinates
    hlam hbase hsum hfixed p
  apply sixNodeMonicQuadraticDirectionalVariation_eq_zero
  intro j
  have hj := congrArg
    (fun y : SixNodePositivePKCoordinateSpace ↦ y.2 j) hcoord
  simpa [sixNodePositivePKCubicInclusion] using hj

/-- Actual affine-normal coefficient derivative on pure incoming-cubic
directions. -/
def sixNodePositiveFactorNormalOnCubicMap
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeCubicCoefficientVariation →ₗ[ℝ] (Fin 2 → ℝ) :=
  (sixNodePositiveFactorNormalCoefficientTangentMap lam base).comp
    (sixNodePositivePKCubicTangentLift hlam hbase hsum hfixed)

/-- If the actual affine normal does not vary along a pure incoming-cubic
direction, that cubic variation lies in the abstract factorisation-normal
kernel. -/
theorem sixNodePositiveFactorNormalOnCubicMap_kernel_to_factorizationKernel
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation)
    (hp : sixNodePositiveFactorNormalOnCubicMap
        hlam hbase hsum hfixed p = 0) :
    p ∈ LinearMap.ker
      (sixNodeCubicFactorizationNormalMap
        (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let z := sixNodePositivePKCubicTangentLift
    hlam hbase hsum hfixed p
  let p' := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base z.1
  let q := sixNodeCubicDirectionalVariation
    (fun w ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
      base z.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun w ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam w)) base z.1
  let eta := (fderiv ℝ (fun w ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam w)) base) z.1
  let C := threeStepWeightEnergy lam base
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have henergy : threeStepWeightEnergy lam base ≠ 0 := hHpos.ne'
  have hnextPositive :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbase hfixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero
    hlam hnextPositive
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hlam hnextPositive).ne'
  have hdKzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base z.1 = 0 := by
    simpa [z] using
      sixNodePositivePKCubicTangentLift_recoveredVariation
        hlam hbase hsum hfixed p
  have hdUcoeff : ∀ j : Fin 2,
      (fderiv ℝ (fun w ↦
        (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) base) z.1 = 0 := by
    intro j
    have hj := congrFun hp j
    simpa [sixNodePositiveFactorNormalOnCubicMap,
      sixNodePositiveFactorNormalCoefficientTangentMap, z] using hj
  have hdUzero : sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) base z.1 = 0 :=
    sixNodeAffinePolynomialDirectionalVariation_eq_zero hdUcoeff
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  have hfactor : K * (Q * p' + P * q) =
      Polynomial.C eta * K + Polynomial.C C * k₁ := by
    apply Polynomial.funext
    intro t
    have ht := sixNode_explicit_factor_directional_identity_of_regular
      (z := z.1) hlam hdet henergy hdetNext henergyNext t
    rw [hdKzero, hdUzero, hHnext, hKnext] at ht
    simp only [Polynomial.eval_zero, zero_mul, zero_add] at ht
    dsimp [P, Q, K, p', q, k₁, eta, C]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    convert ht using 1 <;> ring
  have hKmonic : Polynomial.IsMonicOfDegree K 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hk₁deg : k₁.natDegree ≤ 1 :=
    sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
  have hk₁dvd : K ∣ Polynomial.C C * k₁ := by
    refine ⟨Q * p' + P * q - Polynomial.C eta, ?_⟩
    calc
      Polynomial.C C * k₁ =
          K * (Q * p' + P * q) - Polynomial.C eta * K := by
        rw [hfactor]
        ring
      _ = K * (Q * p' + P * q - Polynomial.C eta) := by ring
  have hCk₁zero : Polynomial.C C * k₁ = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hk₁dvd
    rw [hKmonic.natDegree_eq]
    exact (Polynomial.natDegree_C_mul_le C k₁).trans_lt
      (hk₁deg.trans_lt (by omega))
  have hk₁zero : k₁ = 0 :=
    (mul_eq_zero.mp hCk₁zero).resolve_left
      (Polynomial.C_ne_zero.mpr henergy)
  have hscalar : Q * p' + P * q = Polynomial.C eta := by
    apply mul_left_cancel₀ hKmonic.monic.ne_zero
    calc
      K * (Q * p' + P * q) =
          Polynomial.C eta * K + Polynomial.C C * k₁ := hfactor
      _ = K * Polynomial.C eta := by rw [hk₁zero]; ring
  have hPmono : Polynomial.IsMonicOfDegree P 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQmono : Polynomial.IsMonicOfDegree Q 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)
  rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff hPmono hQmono]
  let q' : SixNodeCubicCoefficientVariation :=
    ⟨q, mem_degreeLT_three_of_natDegree_le_two
      (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)⟩
  refine ⟨q', eta, ?_⟩
  have hpEq : p' = p.1 := by
    simpa [p', z] using
      sixNodePositivePKCubicTangentLift_cubicVariation
        hlam hbase hsum hfixed p
  simpa [P, Q, q', hpEq] using hscalar

/-- Rank two of the algebraic factorisation normal forces the actual
affine-normal coefficient pair to be onto. -/
theorem
    sixNodePositiveFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2) :
    Function.Surjective
      (sixNodePositiveFactorNormalCoefficientTangentMap lam base) := by
  let U := sixNodePositiveFactorNormalCoefficientTangentMap lam base
  let Uc := sixNodePositiveFactorNormalOnCubicMap
    hlam hbase hsum hfixed
  let N := sixNodeCubicFactorizationNormalMap
    (sixNodeCanonicalCubic lam base)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
  let T : LinearMap.ker Uc →ₗ[ℝ] LinearMap.ker N :=
    { toFun := fun p ↦ ⟨p.1, by
        have hp0 : sixNodePositiveFactorNormalOnCubicMap
            hlam hbase hsum hfixed p.1 = 0 := by
          simpa [Uc] using LinearMap.mem_ker.mp p.2
        have hmem :=
          sixNodePositiveFactorNormalOnCubicMap_kernel_to_factorizationKernel
            hlam hbase hsum hfixed p.1 hp0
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
  have hNker : Module.finrank ℝ (LinearMap.ker N) = 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker N
    rw [hNrank, hNdomain] at hnull
    omega
  have hUckerLe : Module.finrank ℝ (LinearMap.ker Uc) ≤ 1 := by
    have hle := T.finrank_le_finrank_of_injective hT
    simpa [hNker] using hle
  have hUcdomain : Module.finrank ℝ SixNodeCubicCoefficientVariation = 3 :=
    hNdomain
  have hUcnull := LinearMap.finrank_range_add_finrank_ker Uc
  rw [hUcdomain] at hUcnull
  have hUcrangeLe : Module.finrank ℝ (LinearMap.range Uc) ≤ 2 := by
    simpa using (LinearMap.range Uc).finrank_le
  have hUcrange : Module.finrank ℝ (LinearMap.range Uc) = 2 := by
    omega
  have hUctop : LinearMap.range Uc = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using hUcrange
  have hUcsurj : Function.Surjective Uc := LinearMap.range_eq_top.mp hUctop
  intro y
  obtain ⟨p, hp⟩ := hUcsurj y
  refine ⟨sixNodePositivePKCubicTangentLift
    hlam hbase hsum hfixed p, ?_⟩
  simpa [U, Uc, sixNodePositiveFactorNormalOnCubicMap] using hp

/-- Simple-common-root specialization of the positive affine-normal
submersion. -/
theorem
    sixNodePositiveFactorNormalCoefficientTangentMap_surjective_of_linearGcd
    {lam base : Fin 6 → ℝ} {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Function.Surjective
      (sixNodePositiveFactorNormalCoefficientTangentMap lam base) := by
  apply
    sixNodePositiveFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
      hlam hbase hsum hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    hG hA hB hPA hQB hcoprime

/-- Evaluate the actual affine-normal derivative at two distinct real
arguments. -/
def sixNodePositiveFactorNormalEvaluationTangentMap
    (lam base : Fin 6 → ℝ) (rho sigma : ℝ) :
    SixNodeProbabilityTangent →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![
    sixNodePositiveFactorNormalCoefficientTangentMap lam base z 1 * rho +
      sixNodePositiveFactorNormalCoefficientTangentMap lam base z 0,
    sixNodePositiveFactorNormalCoefficientTangentMap lam base z 1 * sigma +
      sixNodePositiveFactorNormalCoefficientTangentMap lam base z 0]
  map_add' z v := by
    funext j
    fin_cases j <;>
      simp [sixNodePositiveFactorNormalCoefficientTangentMap] <;> ring
  map_smul' c z := by
    funext j
    fin_cases j <;>
      simp [sixNodePositiveFactorNormalCoefficientTangentMap, smul_eq_mul] <;>
        ring

/-- Passing from affine coefficients to evaluation at two distinct points
preserves surjectivity. -/
theorem sixNodePositiveFactorNormalEvaluationTangentMap_surjective
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    (hne : rho ≠ sigma)
    (hsurj : Function.Surjective
      (sixNodePositiveFactorNormalCoefficientTangentMap lam base)) :
    Function.Surjective
      (sixNodePositiveFactorNormalEvaluationTangentMap
        lam base rho sigma) := by
  intro y
  let target := sixNodeRootValuesToAffineCoefficients rho sigma y
  obtain ⟨z, hz⟩ := hsurj target
  refine ⟨z, ?_⟩
  funext j
  fin_cases j
  · change sixNodeAffineCoefficientEval rho
      (sixNodePositiveFactorNormalCoefficientTangentMap
        lam base z) = y 0
    rw [hz]
    exact sixNodeAffineCoefficientEval_rootValues_lower hne y
  · change sixNodeAffineCoefficientEval sigma
      (sixNodePositiveFactorNormalCoefficientTangentMap
        lam base z) = y 1
    rw [hz]
    exact sixNodeAffineCoefficientEval_rootValues_upper hne y

end

end ProofProject
