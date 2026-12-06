module

public import ProofProject.SixNodeOneFacePKStateChart
public import ProofProject.SixNodePositiveCollisionNormalRank

@[expose] public section


/-!
# Actual moving-normal rank on a one-face zero section

The collision-safe one-face `(P,K)` chart lifts arbitrary incoming-cubic
variations while keeping the recovered quadratic fixed to first order.  The
exact factor-coordinate identity then compares the actual affine-normal
derivative with the algebraic cubic-factorisation normal map.  Thus every
rank-two factorisation stratum (coprime or one common root) gives two
independent actual normal directions on the one-face chart.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

/-- First variation of the actual affine factor-normal coefficients along
the retained one-face tangent. -/
def sixNodeOneFaceFactorNormalCoefficientTangentMap
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) :
    sixNodeOneFaceRetainedTangent alpha →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := fun j ↦
    (fderiv ℝ (fun w ↦
      (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) base) z.1
  map_add' z v := by
    funext j
    exact map_add _ _ _
  map_smul' c z := by
    funext j
    exact map_smul _ _ _

/-- Embed a cubic variation as a pure incoming-cubic direction in the
one-face `(P,K)` coordinate space. -/
def sixNodeOneFacePKCubicInclusion :
    SixNodeCubicCoefficientVariation →ₗ[ℝ]
      SixNodeOneFacePKCoordinateSpace where
  toFun p := ((Polynomial.degreeLTEquiv ℝ 3) p, 0)
  map_add' p q := by simp
  map_smul' c p := by simp

/-- The retained one-face tangent with prescribed incoming-cubic variation
and zero recovered-quadratic variation. -/
def sixNodeOneFacePKCubicTangentLift
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeCubicCoefficientVariation →ₗ[ℝ]
      sixNodeOneFaceRetainedTangent alpha :=
  (sixNodeOneFacePKCoordinateLinearEquiv_of_fixedSheet
      hlam hap hbaseAlpha hsum hdet henergy hfixed).symm.toLinearMap.comp
    sixNodeOneFacePKCubicInclusion

theorem sixNodeOneFacePKCubicTangentLift_coordinates
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation) :
    sixNodeOneFacePKCoordinateFDeriv lam base alpha
        (sixNodeOneFacePKCubicTangentLift
          hlam hap hbaseAlpha hsum hdet henergy hfixed p) =
      sixNodeOneFacePKCubicInclusion p := by
  rw [← sixNodeOneFacePKCoordinateLinearEquiv_coe
    hlam hap hbaseAlpha hsum hdet henergy hfixed]
  exact (sixNodeOneFacePKCoordinateLinearEquiv_of_fixedSheet
    hlam hap hbaseAlpha hsum hdet henergy hfixed).apply_symm_apply _

/-- The incoming-cubic variation of the pure cubic lift is prescribed. -/
theorem sixNodeOneFacePKCubicTangentLift_cubicVariation
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation) :
    sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam) base
        (sixNodeOneFacePKCubicTangentLift
          hlam hap hbaseAlpha hsum hdet henergy hfixed p).1 = p.1 := by
  have hcoord := sixNodeOneFacePKCubicTangentLift_coordinates
    hlam hap hbaseAlpha hsum hdet henergy hfixed p
  have hcoeff (j : Fin 3) :
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base)
          (sixNodeOneFacePKCubicTangentLift
            hlam hap hbaseAlpha hsum hdet henergy hfixed p).1 =
        (Polynomial.degreeLTEquiv ℝ 3 p) j := by
    have hj := congrArg
      (fun y : SixNodeOneFacePKCoordinateSpace ↦ y.1 j) hcoord
    simpa [sixNodeOneFacePKCubicInclusion] using hj
  have h0 : (fderiv ℝ
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 0) base)
        (sixNodeOneFacePKCubicTangentLift
          hlam hap hbaseAlpha hsum hdet henergy hfixed p).1 =
      p.1.coeff 0 := by
    simpa [Polynomial.degreeLTEquiv] using hcoeff (0 : Fin 3)
  have h1 : (fderiv ℝ
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 1) base)
        (sixNodeOneFacePKCubicTangentLift
          hlam hap hbaseAlpha hsum hdet henergy hfixed p).1 =
      p.1.coeff 1 := by
    simpa [Polynomial.degreeLTEquiv] using hcoeff (1 : Fin 3)
  have h2 : (fderiv ℝ
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 2) base)
        (sixNodeOneFacePKCubicTangentLift
          hlam hap hbaseAlpha hsum hdet henergy hfixed p).1 =
      p.1.coeff 2 := by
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

/-- A retained tangent keeps the recovered root at the deleted node fixed
to first order. -/
theorem sixNodeOneFaceRetainedRecoveredVariation_eval_deleted_eq_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (z : sixNodeOneFaceRetainedTangent alpha) :
    (sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base z.1).eval
        (lam alpha) = 0 := by
  have hKalpha :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam alpha) = 0 := by
    have hi := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy alpha
    rw [hbaseAlpha, zero_mul] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam alpha ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
    exact (mul_eq_zero.mp
      (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff
  have hi := sixNode_explicit_recovery_directional_identity_of_regular
    (z := z.1) hlam hdet henergy alpha
  rw [z.property.2, hbaseAlpha, hKalpha] at hi
  simp only [zero_mul, zero_add] at hi
  have hcoeff : threeStepWeightEnergy lam base *
      sixNodeNodalWeight lam alpha ≠ 0 :=
    mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
  exact (mul_eq_zero.mp
    (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff

/-- The recovered quadratic has zero full first variation along the pure
cubic lift. -/
theorem sixNodeOneFacePKCubicTangentLift_recoveredVariation
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (p : SixNodeCubicCoefficientVariation) :
    sixNodeMonicQuadraticDirectionalVariation
        (sixNodeExplicitRecoveredQuadratic lam) base
        (sixNodeOneFacePKCubicTangentLift
          hlam hap hbaseAlpha hsum hdet henergy hfixed p).1 = 0 := by
  let z := sixNodeOneFacePKCubicTangentLift
    hlam hap hbaseAlpha hsum hdet henergy hfixed p
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base z.1
  have hcoord := sixNodeOneFacePKCubicTangentLift_coordinates
    hlam hap hbaseAlpha hsum hdet henergy hfixed p
  have hdKone : dK.coeff 1 = 0 := by
    have hj := congrArg
      (fun y : SixNodeOneFacePKCoordinateSpace ↦ y.2) hcoord
    simpa [dK, z, sixNodeOneFacePKCubicInclusion,
      sixNodeMonicQuadraticDirectionalVariation] using hj
  have hdKalpha : dK.eval (lam alpha) = 0 := by
    simpa [dK, z] using
      sixNodeOneFaceRetainedRecoveredVariation_eval_deleted_eq_zero
        hlam hbaseAlpha hdet henergy z
  have hdKzero : dK.coeff 0 = 0 := by
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
        (lam alpha), hdKone] at hdKalpha
    simpa using hdKalpha
  apply Polynomial.ext
  intro n
  by_cases hn0 : n = 0
  · subst n
    exact hdKzero
  by_cases hn1 : n = 1
  · subst n
    exact hdKone
  have htwo : 2 ≤ n := by omega
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
      htwo)

/-- Actual affine-normal derivative restricted to pure incoming-cubic
directions on the one-face chart. -/
def sixNodeOneFaceFactorNormalOnCubicMap
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeCubicCoefficientVariation →ₗ[ℝ] (Fin 2 → ℝ) :=
  (sixNodeOneFaceFactorNormalCoefficientTangentMap
      lam base alpha).comp
    (sixNodeOneFacePKCubicTangentLift
      hlam hap hbaseAlpha hsum hdet henergy hfixed)

/-- Vanishing of the actual affine normal on a pure cubic lift places that
cubic variation in the algebraic factorisation-normal kernel. -/
theorem sixNodeOneFaceFactorNormalOnCubicMap_kernel_to_factorizationKernel
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
    (p : SixNodeCubicCoefficientVariation)
    (hp : sixNodeOneFaceFactorNormalOnCubicMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed p = 0) :
    p ∈ LinearMap.ker
      (sixNodeCubicFactorizationNormalMap
        (sixNodeCanonicalCubic lam base)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let z := sixNodeOneFacePKCubicTangentLift
    hlam hap hbaseAlpha hsum hdet henergy hfixed p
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
  have hdKzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base z.1 = 0 := by
    simpa [z] using
      sixNodeOneFacePKCubicTangentLift_recoveredVariation
        hlam hap hbaseAlpha hsum hdet henergy hfixed p
  have hdUcoeff : ∀ j : Fin 2,
      (fderiv ℝ (fun w ↦
        (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) base) z.1 = 0 := by
    intro j
    have hj := congrFun hp j
    simpa [sixNodeOneFaceFactorNormalOnCubicMap,
      sixNodeOneFaceFactorNormalCoefficientTangentMap, z] using hj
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
      sixNodeOneFacePKCubicTangentLift_cubicVariation
        hlam hap hbaseAlpha hsum hdet henergy hfixed p
  simpa [P, Q, q', hpEq] using hscalar

/-- Algebraic factorisation-normal rank two forces the actual one-face
affine-normal coefficient pair to be onto. -/
theorem
    sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2) :
    Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha) := by
  let U := sixNodeOneFaceFactorNormalCoefficientTangentMap lam base alpha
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
  have hNker : Module.finrank ℝ (LinearMap.ker N) = 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker N
    rw [hNrank, hNdomain] at hnull
    omega
  have hUckerLe : Module.finrank ℝ (LinearMap.ker Uc) ≤ 1 := by
    have hle := T.finrank_le_finrank_of_injective hT
    simpa [hNker] using hle
  have hUcnull := LinearMap.finrank_range_add_finrank_ker Uc
  rw [hNdomain] at hUcnull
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
  refine ⟨sixNodeOneFacePKCubicTangentLift
    hlam hap hbaseAlpha hsum hdet henergy hfixed p, ?_⟩
  simpa [U, Uc, sixNodeOneFaceFactorNormalOnCubicMap] using hp

/-- Coprime specialization of the one-face affine-normal submersion. -/
theorem sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_coprime
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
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
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha) := by
  apply
    sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    (sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)) hcoprime

/-- Simple-common-root specialization of the one-face affine-normal
submersion. -/
theorem sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_linearGcd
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
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha) := by
  apply
    sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    hG hA hB hPA hQB hcoprime

/-- Evaluate the actual affine-normal derivative at the two recovered
roots. -/
def sixNodeOneFaceFactorNormalEvaluationTangentMap
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (rho sigma : ℝ) :
    sixNodeOneFaceRetainedTangent alpha →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![
    sixNodeOneFaceFactorNormalCoefficientTangentMap lam base alpha z 1 * rho +
      sixNodeOneFaceFactorNormalCoefficientTangentMap lam base alpha z 0,
    sixNodeOneFaceFactorNormalCoefficientTangentMap lam base alpha z 1 * sigma +
      sixNodeOneFaceFactorNormalCoefficientTangentMap lam base alpha z 0]
  map_add' z v := by
    funext j
    fin_cases j <;>
      simp [sixNodeOneFaceFactorNormalCoefficientTangentMap] <;> ring
  map_smul' c z := by
    funext j
    fin_cases j <;>
      simp [sixNodeOneFaceFactorNormalCoefficientTangentMap, smul_eq_mul] <;>
        ring

theorem sixNodeOneFaceFactorNormalEvaluationTangentMap_surjective
    {lam base : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hne : rho ≠ sigma)
    (hsurj : Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha)) :
    Function.Surjective
      (sixNodeOneFaceFactorNormalEvaluationTangentMap
        lam base alpha rho sigma) := by
  intro y
  let target := sixNodeRootValuesToAffineCoefficients rho sigma y
  obtain ⟨z, hz⟩ := hsurj target
  refine ⟨z, ?_⟩
  funext j
  fin_cases j
  · change sixNodeAffineCoefficientEval rho
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha z) = y 0
    rw [hz]
    exact sixNodeAffineCoefficientEval_rootValues_lower hne y
  · change sixNodeAffineCoefficientEval sigma
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha z) = y 1
    rw [hz]
    exact sixNodeAffineCoefficientEval_rootValues_upper hne y

end

end ProofProject
