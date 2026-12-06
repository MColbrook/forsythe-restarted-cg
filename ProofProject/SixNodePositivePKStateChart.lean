module

public import ProofProject.SixNodeLocalFactorChart

@[expose] public section


/-!
# Collision-safe `(P,K)` coordinates at a positive six-node fixed sheet

At a fully self-dual fixed point the usual `(H,K,U)` factor chart is
singular, because its proof of injectivity uses coprimality of the two cubic
factors. The five lower coefficients of the incoming monic cubic `P` and
the recovered monic quadratic `K` remain regular. This module gives
those coefficients as a local chart, without any coprimality
hypothesis.

The kernel calculation is elementary and uses only the exact recovery
identity. If `dP = dK = 0`, differentiating

`w_i P(lambda_i) = H c_i K(lambda_i)`

shows that the tangent vector is a scalar multiple of the base probability
weight. Its coordinate sum is zero, whereas the base weight has sum one,
so that scalar vanishes.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 3000000

/-- The five collision-safe coefficient coordinates: the three lower
coefficients of the incoming monic cubic and the two lower coefficients of
the recovered monic quadratic. -/
abbrev SixNodePositivePKCoordinateSpace :=
  (Fin 3 → ℝ) × (Fin 2 → ℝ)

theorem sixNodePositivePKCoordinateSpace_finrank :
    Module.finrank ℝ SixNodePositivePKCoordinateSpace = 5 := by
  simp [SixNodePositivePKCoordinateSpace]

/-- Centered `(P,K)` coefficients pulled back to the affine probability
tangent chart. -/
def sixNodePositivePKCoordinateMap
    (lam w : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) :
    SixNodePositivePKCoordinateSpace :=
  ((fun j ↦
      (sixNodeCanonicalCubic lam
          (sixNodeProbabilityAffineChart w z)).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam w).coeff (j : ℕ)),
    (fun j ↦
      (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart w z)).coeff (j : ℕ) -
        (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ)))

@[simp]
theorem sixNodePositivePKCoordinateMap_zero (lam w : Fin 6 → ℝ) :
    sixNodePositivePKCoordinateMap lam w 0 = 0 := by
  ext j <;> simp [sixNodePositivePKCoordinateMap]

/-- The displayed derivative of the centered `(P,K)` coefficient map. -/
noncomputable def sixNodePositivePKCoordinateFDeriv
    (lam w : Fin 6 → ℝ) :
    SixNodeProbabilityTangent →L[ℝ] SixNodePositivePKCoordinateSpace :=
  (ContinuousLinearMap.pi fun (j : Fin 3) ↦
      (fderiv ℝ
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w).comp
          (LinearMap.ker sixNodeWeightSumLinear).subtypeL).prod
    (ContinuousLinearMap.pi fun (j : Fin 2) ↦
      (fderiv ℝ
        (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w).comp
          (LinearMap.ker sixNodeWeightSumLinear).subtypeL)

@[simp]
theorem sixNodePositivePKCoordinateFDeriv_apply_fst
    (lam w : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) (j : Fin 3) :
    (sixNodePositivePKCoordinateFDeriv lam w z).1 j =
      (fderiv ℝ
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w) z.1 :=
  rfl

@[simp]
theorem sixNodePositivePKCoordinateFDeriv_apply_snd
    (lam w : Fin 6 → ℝ) (z : SixNodeProbabilityTangent) (j : Fin 2) :
    (sixNodePositivePKCoordinateFDeriv lam w z).2 j =
      (fderiv ℝ
        (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z.1 :=
  rfl

/-- Exact first jet of the centered `(P,K)` coefficient map. -/
theorem hasFDerivAt_sixNodePositivePKCoordinateMap_of_positive
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    HasFDerivAt (sixNodePositivePKCoordinateMap lam w)
      (sixNodePositivePKCoordinateFDeriv lam w) 0 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hweight := hasFDerivAt_sixNodeProbabilityAffineChart w
  have hP : HasFDerivAt
      (fun z ↦ (sixNodePositivePKCoordinateMap lam w z).1)
      (ContinuousLinearMap.pi fun (j : Fin 3) ↦
        (fderiv ℝ
          (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w).comp
            (LinearMap.ker sixNodeWeightSumLinear).subtypeL) 0 := by
    rw [hasFDerivAt_pi']
    intro j
    have hout : HasFDerivAt
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ))
        (fderiv ℝ
          (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w) w :=
      (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt
        (by simp) |>.hasFDerivAt
    have houtAt : HasFDerivAt
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ))
        (fderiv ℝ
          (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w)
        (sixNodeProbabilityAffineChart w 0) := by
      simpa using hout
    have hcomp := houtAt.comp 0 hweight
    simpa [sixNodePositivePKCoordinateMap] using
      hcomp.sub_const ((sixNodeCanonicalCubic lam w).coeff (j : ℕ))
  have hK : HasFDerivAt
      (fun z ↦ (sixNodePositivePKCoordinateMap lam w z).2)
      (ContinuousLinearMap.pi fun (j : Fin 2) ↦
        (fderiv ℝ
          (fun v ↦
            (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w).comp
            (LinearMap.ker sixNodeWeightSumLinear).subtypeL) 0 := by
    rw [hasFDerivAt_pi']
    intro j
    have hout : HasFDerivAt
        (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ))
        (fderiv ℝ
          (fun v ↦
            (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) w :=
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        hlam hdet henergy j).differentiableAt (by simp) |>.hasFDerivAt
    have houtAt : HasFDerivAt
        (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ))
        (fderiv ℝ
          (fun v ↦
            (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w)
        (sixNodeProbabilityAffineChart w 0) := by
      simpa using hout
    have hcomp := houtAt.comp 0 hweight
    simpa [sixNodePositivePKCoordinateMap] using
      hcomp.sub_const
        ((sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ))
  exact hP.prodMk hK

/-- Smoothness of the centered `(P,K)` coefficient map. -/
theorem contDiffAt_sixNodePositivePKCoordinateMap_of_positive
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    ContDiffAt ℝ ⊤ (sixNodePositivePKCoordinateMap lam w) 0 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hweight : ContDiffAt ℝ ⊤
      (sixNodeProbabilityAffineChart w) (0 : SixNodeProbabilityTangent) := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : SixNodeProbabilityTangent ↦ w) 0 := contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun z : SixNodeProbabilityTangent ↦ (z.1 : Fin 6 → ℝ)) 0 :=
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.contDiff.contDiffAt
    exact hconst.add hsub
  have hP : ContDiffAt ℝ ⊤
      (fun z ↦ (sixNodePositivePKCoordinateMap lam w z).1) 0 := by
    rw [contDiffAt_pi]
    intro j
    have hout : ContDiffAt ℝ ⊤
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ))
        (sixNodeProbabilityAffineChart w 0) := by
      simpa using contDiffAt_sixNodeCanonicalCubic_coeff hdet j
    exact (hout.comp 0 hweight).sub contDiffAt_const
  have hK : ContDiffAt ℝ ⊤
      (fun z ↦ (sixNodePositivePKCoordinateMap lam w z).2) 0 := by
    rw [contDiffAt_pi]
    intro j
    have hout : ContDiffAt ℝ ⊤
        (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ))
        (sixNodeProbabilityAffineChart w 0) := by
      simpa using contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        hlam hdet henergy j
    exact (hout.comp 0 hweight).sub contDiffAt_const
  exact hP.prodMk hK

/-- The `(P,K)` differential has trivial kernel at every positive fixed
sheet, including the fully self-dual (cubic-gcd) sheet. -/
theorem sixNodePositivePKCoordinateFDeriv_ker_eq_zero_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (z : SixNodeProbabilityTangent)
    (hker : sixNodePositivePKCoordinateFDeriv lam w z = 0) :
    z = 0 := by
  let P := sixNodeCanonicalCubic lam w
  let C := threeStepWeightEnergy lam w
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) w z.1
  let dH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z.1
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have henergy : C ≠ 0 := by
    simpa [C] using (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hpcoeff (j : Fin 3) :
      (fderiv ℝ
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w) z.1 = 0 := by
    have hj := congrArg (fun y : SixNodePositivePKCoordinateSpace ↦ y.1 j) hker
    simpa using hj
  have hpzero : p = 0 := by
    have h0 : (fderiv ℝ
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff 0) w) z.1 = 0 := by
      simpa using hpcoeff (0 : Fin 3)
    have h1 : (fderiv ℝ
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff 1) w) z.1 = 0 := by
      simpa using hpcoeff (1 : Fin 3)
    have h2 : (fderiv ℝ
        (fun v ↦ (sixNodeCanonicalCubic lam v).coeff 2) w) z.1 = 0 := by
      simpa using hpcoeff (2 : Fin 3)
    dsimp only [p]
    rw [sixNodeCubicDirectionalVariation, h0, h1, h2]
    simp
  have hkcoeff (j : Fin 2) :
      (fderiv ℝ
        (fun v ↦
          (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ)) w) z.1 = 0 := by
    have hj := congrArg (fun y : SixNodePositivePKCoordinateSpace ↦ y.2 j) hker
    simpa using hj
  have hkzero : sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w z.1 = 0 :=
    sixNodeMonicQuadraticDirectionalVariation_eq_zero hkcoeff
  have hPne (i : Fin 6) : P.eval (lam i) ≠ 0 := by
    simpa [P, sixNodeCanonicalCubic_eval] using
      sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
        hlam hw hfixed i
  have hscale (i : Fin 6) : C * z.1 i = dH * w i := by
    have hrec := sixNode_explicit_recovery_directional_identity
      (z := z.1) hlam hw i
    have hbaseRec := sixNode_explicit_recovery_identity_of_positive hlam hw i
    have hrec' : z.1 i * P.eval (lam i) =
        dH * sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) := by
      rw [show sixNodeCubicDirectionalVariation
          (sixNodeCanonicalCubic lam) w z.1 = 0 by simpa [p] using hpzero,
        hkzero] at hrec
      simpa [P, dH] using hrec
    have hbaseRec' : w i * P.eval (lam i) =
        C * sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) := by
      simpa [P, C] using hbaseRec
    have hmul : (C * z.1 i - dH * w i) * P.eval (lam i) = 0 := by
      linear_combination C * hrec' - dH * hbaseRec'
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (hPne i))
  have hterm (i : Fin 6) : z.1 i = dH * w i / C := by
    apply (eq_div_iff henergy).2
    calc
      z.1 i * C = C * z.1 i := by ring
      _ = dH * w i := hscale i
  have hsumZ : ∑ i : Fin 6, z.1 i = 0 := z.property
  simp_rw [hterm] at hsumZ
  have hsumScaled :
      ∑ i : Fin 6, dH * w i / C = dH / C := by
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

theorem sixNodePositivePKCoordinateFDeriv_injective_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Function.Injective (sixNodePositivePKCoordinateFDeriv lam w) := by
  intro z v hzv
  have hzero : sixNodePositivePKCoordinateFDeriv lam w (z - v) = 0 := by
    rw [map_sub, hzv, sub_self]
  exact sub_eq_zero.mp
    (sixNodePositivePKCoordinateFDeriv_ker_eq_zero_of_positive_fixedSheet
      hlam hw hsum hfixed (z - v) hzero)

/-- The collision-safe coefficient differential as a continuous linear
equivalence. -/
noncomputable def sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    SixNodeProbabilityTangent ≃L[ℝ] SixNodePositivePKCoordinateSpace := by
  let L := sixNodePositivePKCoordinateFDeriv lam w
  have hinj : Function.Injective L :=
    sixNodePositivePKCoordinateFDeriv_injective_of_positive_fixedSheet
      hlam hw hsum hfixed
  have hdim : Module.finrank ℝ SixNodeProbabilityTangent =
      Module.finrank ℝ SixNodePositivePKCoordinateSpace := by
    rw [sixNodeProbabilityTangent_finrank,
      sixNodePositivePKCoordinateSpace_finrank]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem sixNodePositivePKCoordinateLinearEquiv_coe
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
      hlam hw hsum hfixed :
        SixNodeProbabilityTangent →L[ℝ] SixNodePositivePKCoordinateSpace) =
      sixNodePositivePKCoordinateFDeriv lam w := by
  rfl

theorem hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    HasFDerivAt (sixNodePositivePKCoordinateMap lam w)
      (sixNodePositivePKCoordinateLinearEquiv_of_positive_fixedSheet
        hlam hw hsum hfixed :
        SixNodeProbabilityTangent →L[ℝ] SixNodePositivePKCoordinateSpace) 0 := by
  rw [sixNodePositivePKCoordinateLinearEquiv_coe hlam hw hsum hfixed]
  exact hasFDerivAt_sixNodePositivePKCoordinateMap_of_positive hlam hw

/-- An local `(P,K)` coordinate chart at a positive fixed sheet,
with no coprimality assumption. -/
noncomputable def sixNodePositivePKCoordinateHomeomorph_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    OpenPartialHomeomorph SixNodeProbabilityTangent
      SixNodePositivePKCoordinateSpace :=
  (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).toOpenPartialHomeomorph
      (sixNodePositivePKCoordinateMap lam w)
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed)
      (by simp)

theorem zero_mem_sixNodePositivePKCoordinateHomeomorph_source
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (0 : SixNodeProbabilityTangent) ∈
      (sixNodePositivePKCoordinateHomeomorph_of_positive_fixedSheet
        hlam hw hsum hfixed).source := by
  exact (contDiffAt_sixNodePositivePKCoordinateMap_of_positive hlam hw).mem_toOpenPartialHomeomorph_source
      (hasFDerivAt_sixNodePositivePKCoordinateMap_equiv_of_positive_fixedSheet
        hlam hw hsum hfixed)
      (by simp)

end

end ProofProject
