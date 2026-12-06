module

public import ProofProject.SixNodeOneFacePKStateChart
public import ProofProject.SixNodeSignedEndpointWeightChart

@[expose] public section


/-!
# Collision-safe incoming-cubic coordinates on a two-face zero section

At two deleted weights the retained probability tangent has dimension three.
The three lower coefficients of the incoming monic cubic are collision-safe
coordinates on that tangent.  The two persistent recovered-quadratic roots at
the deleted spectral nodes force its affine first variation to vanish, so no
quadratic coefficient is needed in this two-face chart.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- The three constraints defining the retained two-face tangent. -/
def sixNodeTwoFaceRetainedConstraint (gamma beta : Fin 6) :
    (Fin 6 → ℝ) →ₗ[ℝ] ℝ × (ℝ × ℝ) where
  toFun v := (∑ i : Fin 6, v i, (v gamma, v beta))
  map_add' v z := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rfl
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rfl

theorem ker_sixNodeTwoFaceRetainedConstraint (gamma beta : Fin 6) :
    LinearMap.ker (sixNodeTwoFaceRetainedConstraint gamma beta) =
      sixNodeSignedEndpointRetainedTangent gamma beta := by
  ext v
  simp only [LinearMap.mem_ker, sixNodeTwoFaceRetainedConstraint]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,
      congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) h,
      congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) h⟩
  · rintro ⟨hsum, hgamma, hbeta⟩
    simp [hsum, hgamma, hbeta]

theorem sixNodeTwoFaceRetainedConstraint_surjective
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) :
    Function.Surjective (sixNodeTwoFaceRetainedConstraint gamma beta) := by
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

/-- The retained tangent at two distinct deleted coordinates has dimension
three. -/
theorem sixNodeTwoFaceRetainedTangent_finrank
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) :
    Module.finrank ℝ (sixNodeSignedEndpointRetainedTangent gamma beta) = 3 := by
  let L := sixNodeTwoFaceRetainedConstraint gamma beta
  have hsurj : Function.Surjective L :=
    sixNodeTwoFaceRetainedConstraint_surjective hgb hgp hbp
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker : LinearMap.ker L =
      sixNodeSignedEndpointRetainedTangent gamma beta :=
    ker_sixNodeTwoFaceRetainedConstraint gamma beta
  rw [hrange, hker] at hrankNullity
  have hsource : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
  have htop : Module.finrank ℝ
      (⊤ : Submodule ℝ (ℝ × (ℝ × ℝ))) = 3 := by simp
  rw [htop, hsource] at hrankNullity
  omega

/-- Differential of the three incoming-cubic coefficient coordinates. -/
noncomputable def sixNodeTwoFacePCoordinateFDeriv
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ]
      (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun (j : Fin 3) ↦
    (fderiv ℝ
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
        (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL

@[simp]
theorem sixNodeTwoFacePCoordinateFDeriv_apply
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) (j : Fin 3) :
    sixNodeTwoFacePCoordinateFDeriv lam base gamma beta z j =
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base) z.1 :=
  rfl

/-- The incoming-cubic differential has trivial kernel at every regular
two-face fixed sheet.  No factor-coprimality hypothesis is used. -/
theorem sixNodeTwoFacePCoordinateFDeriv_ker_eq_zero_of_fixedSheet
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (z : sixNodeSignedEndpointRetainedTangent gamma beta)
    (hker : sixNodeTwoFacePCoordinateFDeriv
      lam base gamma beta z = 0) :
    z = 0 := by
  let P := sixNodeCanonicalCubic lam base
  let C := threeStepWeightEnergy lam base
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base z.1
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base z.1
  let dH := (fderiv ℝ
    (fun w ↦ threeStepWeightEnergy lam w) base) z.1
  have hpcoeff (j : Fin 3) :
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base)
          z.1 = 0 := by
    have hj := congrArg (fun y : Fin 3 → ℝ ↦ y j) hker
    simpa using hj
  have hpzero : p = 0 := by
    have h0 := hpcoeff (0 : Fin 3)
    have h1 := hpcoeff (1 : Fin 3)
    have h2 := hpcoeff (2 : Fin 3)
    have h0' : (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 0) base) z.1 = 0 := by
      simpa using h0
    have h1' : (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 1) base) z.1 = 0 := by
      simpa using h1
    have h2' : (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 2) base) z.1 = 0 := by
      simpa using h2
    dsimp only [p]
    rw [sixNodeCubicDirectionalVariation, h0', h1', h2']
    simp
  have hKgamma :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam gamma) = 0 := by
    have hi := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy gamma
    rw [hbaseGamma, zero_mul] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp
      (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff
  have hKbeta :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam beta) = 0 := by
    have hi := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy beta
    rw [hbaseBeta, zero_mul] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp
      (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff
  have hdKgamma : dK.eval (lam gamma) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy gamma
    rw [z.property.2.1, hbaseGamma, hKgamma] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp
      (by simpa [dK, mul_assoc] using hi.symm)).resolve_left hcoeff
  have hdKbeta : dK.eval (lam beta) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy beta
    rw [z.property.2.2, hbaseBeta, hKbeta] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp
      (by simpa [dK, mul_assoc] using hi.symm)).resolve_left hcoeff
  have hdKzero : dK = 0 := by
    have hdegree :=
      sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one
        (sixNodeExplicitRecoveredQuadratic lam) base z.1
    exact polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
      hdegree (hlam.ne hgb) hdKgamma hdKbeta
  have hPne (i : Fin 6) : P.eval (lam i) ≠ 0 := by
    have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
    intro hzero
    rw [show (sixNodeCanonicalCubic lam base).eval (lam i) =
        P.eval (lam i) by rfl, hzero, zero_mul] at hprod
    exact henergy hprod.symm
  have hscale (i : Fin 6) : C * z.1 i = dH * base i := by
    have hrec := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy i
    have hbaseRec := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy i
    have hrec' : z.1 i * P.eval (lam i) =
        dH * sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) := by
      rw [show sixNodeCubicDirectionalVariation
          (sixNodeCanonicalCubic lam) base z.1 = 0 by
            simpa [p] using hpzero,
        show sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) base z.1 = 0 by
            simpa [dK] using hdKzero] at hrec
      simpa [P, dH] using hrec
    have hbaseRec' : base i * P.eval (lam i) =
        C * sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) := by
      simpa [P, C] using hbaseRec
    have hmul : (C * z.1 i - dH * base i) * P.eval (lam i) = 0 := by
      linear_combination C * hrec' - dH * hbaseRec'
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (hPne i))
  have hterm (i : Fin 6) : z.1 i = dH * base i / C := by
    apply (eq_div_iff henergy).2
    calc
      z.1 i * C = C * z.1 i := by ring
      _ = dH * base i := hscale i
  have hsumZ : ∑ i : Fin 6, z.1 i = 0 := z.property.1
  simp_rw [hterm] at hsumZ
  have hsumScaled :
      ∑ i : Fin 6, dH * base i / C = dH / C := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
    ring
  rw [hsumScaled] at hsumZ
  have hdH : dH = 0 := by
    calc
      dH = (dH / C) * C := (div_mul_cancel₀ dH henergy).symm
      _ = 0 := by rw [hsumZ]; simp
  apply Subtype.ext
  funext i
  rw [hterm, hdH]
  simp

theorem sixNodeTwoFacePCoordinateFDeriv_injective_of_fixedSheet
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    Function.Injective
      (sixNodeTwoFacePCoordinateFDeriv lam base gamma beta) := by
  intro z v hzv
  have hzero : sixNodeTwoFacePCoordinateFDeriv
      lam base gamma beta (z - v) = 0 := by
    rw [map_sub, hzv, sub_self]
  exact sub_eq_zero.mp
    (sixNodeTwoFacePCoordinateFDeriv_ker_eq_zero_of_fixedSheet
      hlam hgb hbaseGamma hbaseBeta hsum hdet henergy hfixed
        (z - v) hzero)

/-- The collision-safe two-face incoming-cubic differential as a continuous
linear equivalence. -/
noncomputable def sixNodeTwoFacePCoordinateLinearEquiv_of_fixedSheet
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    sixNodeSignedEndpointRetainedTangent gamma beta ≃L[ℝ]
      (Fin 3 → ℝ) := by
  let L := sixNodeTwoFacePCoordinateFDeriv lam base gamma beta
  have hinj : Function.Injective L :=
    sixNodeTwoFacePCoordinateFDeriv_injective_of_fixedSheet
      hlam hgb hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hdim : Module.finrank ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) =
      Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [sixNodeTwoFaceRetainedTangent_finrank hgb hgp hbp]
    simp
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem sixNodeTwoFacePCoordinateLinearEquiv_coe
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    (sixNodeTwoFacePCoordinateLinearEquiv_of_fixedSheet
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed :
        sixNodeSignedEndpointRetainedTangent gamma beta →
          (Fin 3 → ℝ)) =
      sixNodeTwoFacePCoordinateFDeriv lam base gamma beta := by
  rfl

end

end ProofProject
