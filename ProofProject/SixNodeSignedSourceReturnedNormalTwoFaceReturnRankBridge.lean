module

public import ProofProject.SixNodeFactorCollisionNormalRank
public import ProofProject.SixNodeBoundaryFactorCoordinates

@[expose] public section


/-!
# Transport of the cubic collision rank to the retained affine normal

The signed endpoint amplitudes have zero first derivative at the zero
section. The only first-order variables are therefore the three retained
weight directions. This file compares their actual affine-factor-normal
variation with the finite-dimensional cubic obstruction classified in
`SixNodeFactorCollisionNormalRank`.

The comparison needed for the regular square constructor is
one-sided: if the actual affine-normal variation vanishes, the incoming
cubic variation lies in the factorisation-obstruction kernel. The
incoming cubic-variation map is injective. Hence, whenever the algebraic
obstruction has rank two (coprime or one-common-root locus), the actual
retained normal map is surjective. No such promotion is made on the
degree-two-gcd locus.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- The three independent linear constraints cutting out the retained
weight tangent. -/
def sixNodeSignedEndpointRetainedConstraint
    (gamma beta : Fin 6) :
    (Fin 6 → ℝ) →ₗ[ℝ] ℝ × (ℝ × ℝ) where
  toFun v := (∑ i : Fin 6, v i, (v gamma, v beta))
  map_add' v z := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rfl
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rfl

/-- The retained tangent is the kernel of the displayed three
constraints. -/
theorem ker_sixNodeSignedEndpointRetainedConstraint
    (gamma beta : Fin 6) :
    LinearMap.ker (sixNodeSignedEndpointRetainedConstraint gamma beta) =
      sixNodeSignedEndpointRetainedTangent gamma beta := by
  ext v
  simp only [LinearMap.mem_ker,
    sixNodeSignedEndpointRetainedConstraint]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,
      congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) h,
      congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) h⟩
  · rintro ⟨hsum, hgamma, hbeta⟩
    simp [hsum, hgamma, hbeta]

/-- Three distinct coordinates give a right inverse to the retained
constraint map. -/
theorem sixNodeSignedEndpointRetainedConstraint_surjective
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) :
    Function.Surjective
      (sixNodeSignedEndpointRetainedConstraint gamma beta) := by
  rintro ⟨s, a, b⟩
  let v : Fin 6 → ℝ :=
    Pi.single gamma a + Pi.single beta b +
      Pi.single pivot (s - a - b)
  refine ⟨v, ?_⟩
  apply Prod.ext
  · change (∑ i : Fin 6, v i) = s
    dsimp only [v]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp
  · apply Prod.ext
    · change v gamma = a
      simp [v, Pi.single_apply, hgb, hgp]
    · change v beta = b
      simp [v, Pi.single_apply, hgb, hgb.symm, hbp]

/-- The retained tangent has dimension three. -/
theorem sixNodeSignedEndpointRetainedTangent_finrank
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) :
    Module.finrank ℝ (sixNodeSignedEndpointRetainedTangent gamma beta) = 3 := by
  let L := sixNodeSignedEndpointRetainedConstraint gamma beta
  have hsurj : Function.Surjective L :=
    sixNodeSignedEndpointRetainedConstraint_surjective hgb hgp hbp
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker : LinearMap.ker L =
      sixNodeSignedEndpointRetainedTangent gamma beta :=
    ker_sixNodeSignedEndpointRetainedConstraint gamma beta
  rw [hrange, hker] at hrankNullity
  have hsource : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
  have htarget : Module.finrank ℝ (ℝ × (ℝ × ℝ)) = 3 := by simp
  have htop : Module.finrank ℝ
      (⊤ : Submodule ℝ (ℝ × (ℝ × ℝ))) = 3 := by simp
  rw [htop, hsource] at hrankNullity
  omega

/-- Incoming monic-cubic variation along a retained weight direction. -/
def sixNodeBoundaryRetainedCubicVariationMap
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeSignedEndpointRetainedTangent gamma beta →ₗ[ℝ]
      SixNodeCubicCoefficientVariation where
  toFun v := ⟨sixNodeCubicDirectionalVariation
      (sixNodeCanonicalCubic lam) base v.1,
    mem_degreeLT_three_of_natDegree_le_two
      (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)⟩
  map_add' v z := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    simp [sixNodeCubicDirectionalVariation, map_add]
    ring
  map_smul' c v := by
    apply Subtype.ext
    simp only [Submodule.coe_smul]
    simp [sixNodeCubicDirectionalVariation, map_smul,
      Polynomial.smul_eq_C_mul]
    ring

/-- Actual coefficient pair of the retained affine-factor-normal
variation. -/
def sixNodeBoundaryRetainedNormalCoefficientMap
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeSignedEndpointRetainedTangent gamma beta →ₗ[ℝ]
      (Fin 2 → ℝ) where
  toFun v := fun j ↦
    (fderiv ℝ (fun w ↦
      (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) base) v.1
  map_add' v z := by
    funext j
    exact map_add _ _ _
  map_smul' c v := by
    funext j
    exact map_smul _ _ _

/-- The polynomial represented by the retained normal coefficient map is
the actual affine directional variation. -/
theorem sixNodeBoundaryRetainedNormalCoefficientMap_polynomial
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) base v.1 =
      Polynomial.C
          (sixNodeBoundaryRetainedNormalCoefficientMap
            lam base gamma beta v 1) * Polynomial.X +
        Polynomial.C
          (sixNodeBoundaryRetainedNormalCoefficientMap
            lam base gamma beta v 0) := by
  rfl

/-- Retained directions keep the recovered quadratic fixed to first
order, independently of any common factor of the limiting cubics. -/
theorem sixNodeBoundaryRetainedRecoveredQuadraticVariation_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    sixNodeMonicQuadraticDirectionalVariation
        (sixNodeExplicitRecoveredQuadratic lam) base v.1 = 0 := by
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base v.1
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hKgamma :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam gamma) = 0 := by
    rw [hKbase]
    simp
  have hKbeta :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam beta) = 0 := by
    rw [hKbase]
    simp
  have hdKgamma : dK.eval (lam gamma) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := v.1) hlam hdet henergy gamma
    rw [v.property.2.1, hbaseGamma, hKgamma] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp (by simpa [dK, mul_assoc] using hi.symm)).resolve_left
      hcoeff
  have hdKbeta : dK.eval (lam beta) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := v.1) hlam hdet henergy beta
    rw [v.property.2.2, hbaseBeta, hKbeta] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp (by simpa [dK, mul_assoc] using hi.symm)).resolve_left
      hcoeff
  have hform := affinePolynomial_eq_of_two_evals
    (R := dK)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (hlam.ne hgb)
  rw [hdKgamma, hdKbeta] at hform
  simpa [dK] using hform

/-- The incoming cubic variation remembers every retained weight
direction.  This uses only boundary regularity and fixedness, not
coprimality of the two limiting cubics. -/
theorem sixNodeBoundaryRetainedCubicVariationMap_injective
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    Function.Injective
      (sixNodeBoundaryRetainedCubicVariationMap
        lam base gamma beta) := by
  let L := sixNodeBoundaryRetainedCubicVariationMap
    lam base gamma beta
  have hker (v : sixNodeSignedEndpointRetainedTangent gamma beta)
      (hv : L v = 0) : v = 0 := by
    let P := sixNodeCanonicalCubic lam base
    let C := threeStepWeightEnergy lam base
    let p := sixNodeCubicDirectionalVariation
      (sixNodeCanonicalCubic lam) base v.1
    let dH := (fderiv ℝ (fun w ↦
      threeStepWeightEnergy lam w) base) v.1
    have hpzero : p = 0 := by
      exact congrArg Subtype.val hv
    have hdKzero :=
      sixNodeBoundaryRetainedRecoveredQuadraticVariation_eq_zero
        hlam hgb hbaseGamma hbaseBeta hdet henergy v
    have hPne (i : Fin 6) : P.eval (lam i) ≠ 0 := by
      have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
      intro hzero
      rw [show (sixNodeCanonicalCubic lam base).eval (lam i) =
          P.eval (lam i) by rfl, hzero, zero_mul] at hprod
      exact henergy hprod.symm
    have hscale (i : Fin 6) : C * v.1 i = dH * base i := by
      have hrec := sixNode_explicit_recovery_directional_identity_of_regular
        (z := v.1) hlam hdet henergy i
      have hbaseRec := sixNode_explicit_recovery_identity_of_regular
        hlam hdet henergy i
      have hpzero' : sixNodeCubicDirectionalVariation
          (sixNodeCanonicalCubic lam) base v.1 = 0 := by
        simpa [p] using hpzero
      have hrec' : v.1 i * P.eval (lam i) =
          dH * sixNodeNodalWeight lam i *
            (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) := by
        rw [hpzero', hdKzero] at hrec
        simpa [P, p, dH] using hrec
      have hbaseRec' : base i * P.eval (lam i) =
          C * sixNodeNodalWeight lam i *
            (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) := by
        simpa [P, C] using hbaseRec
      have hmul : (C * v.1 i - dH * base i) * P.eval (lam i) = 0 := by
        linear_combination C * hrec' - dH * hbaseRec'
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_right (hPne i))
    have hterm (i : Fin 6) : v.1 i = dH * base i / C := by
      apply (eq_div_iff henergy).2
      calc
        v.1 i * C = C * v.1 i := by ring
        _ = dH * base i := hscale i
    have hsumV := v.property.1
    simp_rw [hterm] at hsumV
    have hsumScaled :
        ∑ i : Fin 6, dH * base i / C = dH / C := by
      rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
      ring
    rw [hsumScaled] at hsumV
    have hdH : dH = 0 := by
      have hC : C ≠ 0 := by simpa [C] using henergy
      calc
        dH = (dH / C) * C := (div_mul_cancel₀ dH hC).symm
        _ = 0 := by rw [hsumV]; simp
    apply Subtype.ext
    funext i
    rw [hterm, hdH]
    simp
  intro v z hvz
  have hdiff : L (v - z) = 0 := by
    rw [map_sub, hvz, sub_self]
  exact sub_eq_zero.mp (hker (v - z) hdiff)

/-- Vanishing of the actual retained affine-normal derivative forces the
incoming cubic variation into the abstract factorisation-normal kernel.
This is the one-sided comparison needed to transfer full rank two. -/
theorem
    sixNodeBoundaryRetainedNormalKernel_to_factorizationNormalKernel
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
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
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (hv : sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta v = 0) :
    sixNodeBoundaryRetainedCubicVariationMap
        lam base gamma beta v ∈
      LinearMap.ker
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base v.1
  let q := sixNodeCubicDirectionalVariation
    (fun w ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
      base v.1
  let k₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun w ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam w)) base v.1
  let eta := (fderiv ℝ (fun w ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam w)) base) v.1
  let C := threeStepWeightEnergy lam base
  have hdKzero :=
    sixNodeBoundaryRetainedRecoveredQuadraticVariation_eq_zero
      hlam hgb hbaseGamma hbaseBeta hdet henergy v
  have hdUcoeff : ∀ j : Fin 2,
      (fderiv ℝ (fun w ↦
        (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)) base) v.1 = 0 := by
    intro j
    have hj := congrFun hv j
    simpa [sixNodeBoundaryRetainedNormalCoefficientMap] using hj
  have hdUzero : sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) base v.1 = 0 :=
    sixNodeAffinePolynomialDirectionalVariation_eq_zero hdUcoeff
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  have hfactor : K * (Q * p + P * q) =
      Polynomial.C eta * K + Polynomial.C C * k₁ := by
    apply Polynomial.funext
    intro t
    have ht := sixNode_explicit_factor_directional_identity_of_regular
      (z := v.1) hlam hdet henergy hdetNext henergyNext t
    rw [hdKzero, hdUzero, hHnext, hKnext] at ht
    simp only [Polynomial.eval_zero, zero_mul, zero_add] at ht
    dsimp [P, Q, K, p, q, k₁, eta, C]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    convert ht using 1 <;> ring
  have hKmonic : Polynomial.IsMonicOfDegree K 2 := by
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hk₁deg : k₁.natDegree ≤ 1 :=
    sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
  have hk₁dvd : K ∣ Polynomial.C C * k₁ := by
    refine ⟨Q * p + P * q - Polynomial.C eta, ?_⟩
    calc
      Polynomial.C C * k₁ =
          K * (Q * p + P * q) - Polynomial.C eta * K := by
        rw [hfactor]
        ring
      _ = K * (Q * p + P * q - Polynomial.C eta) := by ring
  have hCk₁zero : Polynomial.C C * k₁ = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hk₁dvd
    rw [hKmonic.natDegree_eq]
    exact (Polynomial.natDegree_C_mul_le C k₁).trans_lt
      (hk₁deg.trans_lt (by omega))
  have hk₁zero : k₁ = 0 :=
    (mul_eq_zero.mp hCk₁zero).resolve_left
      (Polynomial.C_ne_zero.mpr henergy)
  have hscalar : Q * p + P * q = Polynomial.C eta := by
    apply mul_left_cancel₀ hKmonic.monic.ne_zero
    calc
      K * (Q * p + P * q) =
          Polynomial.C eta * K + Polynomial.C C * k₁ := hfactor
      _ = K * Polynomial.C eta := by rw [hk₁zero]; ring
  have hPmono : Polynomial.IsMonicOfDegree P 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQmono : Polynomial.IsMonicOfDegree Q 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam base)
  rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff hPmono hQmono]
  let q' : SixNodeCubicCoefficientVariation :=
    ⟨q, mem_degreeLT_three_of_natDegree_le_two
      (sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _)⟩
  refine ⟨q', eta, ?_⟩
  simpa [sixNodeBoundaryRetainedCubicVariationMap, P, Q, p, q'] using hscalar

/-- Whenever the abstract cubic obstruction has rank two, the actual
retained affine-normal coefficient map is surjective.  In particular this
applies on both the coprime and simple-common-root strata. -/
theorem
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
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
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) := by
  let Pin := sixNodeBoundaryRetainedCubicVariationMap
    lam base gamma beta
  let U := sixNodeBoundaryRetainedNormalCoefficientMap
    lam base gamma beta
  let N := sixNodeCubicFactorizationNormalMap
    (sixNodeCanonicalCubic lam base)
    (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
  have hPin : Function.Injective Pin :=
    sixNodeBoundaryRetainedCubicVariationMap_injective
      hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed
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
  have hT : Function.Injective T := by
    intro v z hvz
    apply Subtype.ext
    apply hPin
    exact congrArg Subtype.val hvz
  have hNdomain : Module.finrank ℝ SixNodeCubicCoefficientVariation = 3 := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 3)]
    simp
  have hNker : Module.finrank ℝ (LinearMap.ker N) = 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker N
    rw [hNrank, hNdomain] at hnull
    omega
  have hUkerLe : Module.finrank ℝ (LinearMap.ker U) ≤ 1 := by
    have hle := T.finrank_le_finrank_of_injective hT
    simpa [hNker] using hle
  have hUdomain : Module.finrank ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) = 3 :=
    sixNodeSignedEndpointRetainedTangent_finrank hgb hgp hbp
  have hUnull := LinearMap.finrank_range_add_finrank_ker U
  rw [hUdomain] at hUnull
  have hUrangeLe : Module.finrank ℝ (LinearMap.range U) ≤ 2 := by
    simpa using (LinearMap.range U).finrank_le
  have hUrange : Module.finrank ℝ (LinearMap.range U) = 2 := by
    omega
  have htop : LinearMap.range U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using hUrange
  exact LinearMap.range_eq_top.mp htop

/-- Coprime specialization of the actual retained-normal submersion. -/
theorem sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_coprime
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) := by
  apply
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    (sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)) hcoprime

/-- Simple-common-root specialization: a common linear factor still gives
an actual rank-two retained normal pair. -/
theorem
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_linear_gcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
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
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) := by
  apply
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    hG hA hB hPA hQB hcoprime

/-- The retained affine normal evaluated at the two endpoint roots. -/
def sixNodeBoundaryRetainedNormalEvaluationMap
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeSignedEndpointRetainedTangent gamma beta →ₗ[ℝ]
      (Fin 2 → ℝ) where
  toFun v := ![
    sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta v 1 * lam gamma +
        sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta v 0,
    sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta v 1 * lam beta +
        sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta v 0]
  map_add' v z := by
    funext j
    fin_cases j <;>
      simp [sixNodeBoundaryRetainedNormalCoefficientMap] <;> ring
  map_smul' c v := by
    funext j
    fin_cases j <;>
      simp [sixNodeBoundaryRetainedNormalCoefficientMap, smul_eq_mul] <;> ring

/-- Surjectivity is unchanged by passing from affine coefficients to the
two distinct endpoint evaluations. -/
theorem sixNodeBoundaryRetainedNormalEvaluationMap_surjective
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hsurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta)) :
    Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta) := by
  intro y
  let target := sixNodeRootValuesToAffineCoefficients
    (lam gamma) (lam beta) y
  obtain ⟨v, hv⟩ := hsurj target
  refine ⟨v, ?_⟩
  funext j
  fin_cases j
  · change
      sixNodeAffineCoefficientEval (lam gamma)
        (sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta v) = y 0
    rw [hv]
    exact sixNodeAffineCoefficientEval_rootValues_lower (hlam.ne hgb) y
  · change
      sixNodeAffineCoefficientEval (lam beta)
        (sixNodeBoundaryRetainedNormalCoefficientMap
          lam base gamma beta v) = y 1
    rw [hv]
    exact sixNodeAffineCoefficientEval_rootValues_upper (hlam.ne hgb) y

end

end ProofProject
