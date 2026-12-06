module

public import ProofProject.SixNodeOneFaceRegularSquare
public import ProofProject.SixNodePositivePKStateChart

@[expose] public section


/-!
# Collision-safe `(P,K)` coordinates on a one-face zero section

At a fixed sheet with one deleted weight, the retained probability tangent
has dimension four.  The three lower coefficients of the incoming monic
cubic, together with one coefficient of the recovered monic quadratic, give
four collision-safe coordinates.  The missing quadratic coefficient is
forced by the persistent recovered root at the deleted node.

This chart is independent of coprimality of the two limiting cubics.  It is
the one-face analogue of `SixNodePositivePKStateChart` and is the common
linear input for the coprime and simple-common-factor normal-rank arguments.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- The two linear constraints defining the retained one-face tangent. -/
def sixNodeOneFaceRetainedConstraint (alpha : Fin 6) :
    (Fin 6 → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun v := (∑ i : Fin 6, v i, v alpha)
  map_add' v z := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rfl
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rfl

theorem ker_sixNodeOneFaceRetainedConstraint (alpha : Fin 6) :
    LinearMap.ker (sixNodeOneFaceRetainedConstraint alpha) =
      sixNodeOneFaceRetainedTangent alpha := by
  ext v
  simp only [LinearMap.mem_ker, sixNodeOneFaceRetainedConstraint]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hsum, halpha⟩
    simp [hsum, halpha]

theorem sixNodeOneFaceRetainedConstraint_surjective
    {alpha pivot : Fin 6} (hap : alpha ≠ pivot) :
    Function.Surjective (sixNodeOneFaceRetainedConstraint alpha) := by
  rintro ⟨s, a⟩
  let v : Fin 6 → ℝ :=
    Pi.single alpha a + Pi.single pivot (s - a)
  refine ⟨v, ?_⟩
  apply Prod.ext
  · change (∑ i : Fin 6, v i) = s
    dsimp only [v]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp
  · change v alpha = a
    simp [v, Pi.single_apply, hap]

/-- The retained tangent at one deleted coordinate has dimension four. -/
theorem sixNodeOneFaceRetainedTangent_finrank
    {alpha pivot : Fin 6} (hap : alpha ≠ pivot) :
    Module.finrank ℝ (sixNodeOneFaceRetainedTangent alpha) = 4 := by
  let L := sixNodeOneFaceRetainedConstraint alpha
  have hsurj : Function.Surjective L :=
    sixNodeOneFaceRetainedConstraint_surjective hap
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker L
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker : LinearMap.ker L = sixNodeOneFaceRetainedTangent alpha :=
    ker_sixNodeOneFaceRetainedConstraint alpha
  rw [hrange, hker] at hrankNullity
  have hsource : Module.finrank ℝ (Fin 6 → ℝ) = 6 := by simp
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (ℝ × ℝ)) = 2 := by simp
  rw [htop, hsource] at hrankNullity
  omega

/-- Three incoming-cubic coefficients and one recovered-quadratic
coefficient form the one-face collision-safe coordinate space. -/
abbrev SixNodeOneFacePKCoordinateSpace := (Fin 3 → ℝ) × ℝ

theorem sixNodeOneFacePKCoordinateSpace_finrank :
    Module.finrank ℝ SixNodeOneFacePKCoordinateSpace = 4 := by
  simp [SixNodeOneFacePKCoordinateSpace]

/-- Differential of the one-face `(P,K)` coordinates.  The quadratic
coordinate is the coefficient of `X`; its constant coefficient is fixed by
the persistent root at the deleted node. -/
noncomputable def sixNodeOneFacePKCoordinateFDeriv
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) :
    sixNodeOneFaceRetainedTangent alpha →L[ℝ]
      SixNodeOneFacePKCoordinateSpace :=
  (ContinuousLinearMap.pi fun (j : Fin 3) ↦
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
          (sixNodeOneFaceRetainedTangent alpha).subtypeL).prod
    ((fderiv ℝ
      (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base).comp
        (sixNodeOneFaceRetainedTangent alpha).subtypeL)

@[simp]
theorem sixNodeOneFacePKCoordinateFDeriv_apply_fst
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (z : sixNodeOneFaceRetainedTangent alpha) (j : Fin 3) :
    (sixNodeOneFacePKCoordinateFDeriv lam base alpha z).1 j =
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base) z.1 :=
  rfl

@[simp]
theorem sixNodeOneFacePKCoordinateFDeriv_apply_snd
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (z : sixNodeOneFaceRetainedTangent alpha) :
    (sixNodeOneFacePKCoordinateFDeriv lam base alpha z).2 =
      (fderiv ℝ
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base)
          z.1 :=
  rfl

/-- The one-face `(P,K)` differential has trivial kernel at every regular
nonnegative fixed sheet.  No factor-coprimality hypothesis is used. -/
theorem sixNodeOneFacePKCoordinateFDeriv_ker_eq_zero_of_fixedSheet
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (z : sixNodeOneFaceRetainedTangent alpha)
    (hker : sixNodeOneFacePKCoordinateFDeriv
      lam base alpha z = 0) :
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
    have hj := congrArg
      (fun y : SixNodeOneFacePKCoordinateSpace ↦ y.1 j) hker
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
  have hkcoeffOne :
      (fderiv ℝ
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base)
          z.1 = 0 := by
    have hj := congrArg
      (fun y : SixNodeOneFacePKCoordinateSpace ↦ y.2) hker
    simpa using hj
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
  have hdKalpha : dK.eval (lam alpha) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy alpha
    rw [z.property.2, hbaseAlpha, hKalpha] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam alpha ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
    exact (mul_eq_zero.mp
      (by simpa [dK, mul_assoc] using hi.symm)).resolve_left hcoeff
  have hdKcoeffOne : dK.coeff 1 = 0 := by
    simpa [dK, sixNodeMonicQuadraticDirectionalVariation] using hkcoeffOne
  have hdKcoeffZero : dK.coeff 0 = 0 := by
    have heval := hdKalpha
    rw [affinePolynomial_eval_eq_coefficients
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
        (lam alpha), hdKcoeffOne] at heval
    simpa using heval
  have hdKzero : dK = 0 := by
    apply Polynomial.ext
    intro n
    by_cases hn0 : n = 0
    · subst n
      exact hdKcoeffZero
    by_cases hn1 : n = 1
    · subst n
      exact hdKcoeffOne
    have htwo : 2 ≤ n := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt
        (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
        htwo)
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

theorem sixNodeOneFacePKCoordinateFDeriv_injective_of_fixedSheet
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    Function.Injective
      (sixNodeOneFacePKCoordinateFDeriv lam base alpha) := by
  intro z v hzv
  have hzero : sixNodeOneFacePKCoordinateFDeriv
      lam base alpha (z - v) = 0 := by
    rw [map_sub, hzv, sub_self]
  exact sub_eq_zero.mp
    (sixNodeOneFacePKCoordinateFDeriv_ker_eq_zero_of_fixedSheet
      hlam hbaseAlpha hsum hdet henergy hfixed (z - v) hzero)

/-- The collision-safe one-face `(P,K)` differential as a continuous
linear equivalence. -/
noncomputable def sixNodeOneFacePKCoordinateLinearEquiv_of_fixedSheet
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
    sixNodeOneFaceRetainedTangent alpha ≃L[ℝ]
      SixNodeOneFacePKCoordinateSpace := by
  let L := sixNodeOneFacePKCoordinateFDeriv lam base alpha
  have hinj : Function.Injective L :=
    sixNodeOneFacePKCoordinateFDeriv_injective_of_fixedSheet
      hlam hbaseAlpha hsum hdet henergy hfixed
  have hdim : Module.finrank ℝ (sixNodeOneFaceRetainedTangent alpha) =
      Module.finrank ℝ SixNodeOneFacePKCoordinateSpace := by
    rw [sixNodeOneFaceRetainedTangent_finrank hap,
      sixNodeOneFacePKCoordinateSpace_finrank]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem sixNodeOneFacePKCoordinateLinearEquiv_coe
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
    (sixNodeOneFacePKCoordinateLinearEquiv_of_fixedSheet
      hlam hap hbaseAlpha hsum hdet henergy hfixed :
        sixNodeOneFaceRetainedTangent alpha →
          SixNodeOneFacePKCoordinateSpace) =
      sixNodeOneFacePKCoordinateFDeriv lam base alpha := by
  rfl

end

end ProofProject
