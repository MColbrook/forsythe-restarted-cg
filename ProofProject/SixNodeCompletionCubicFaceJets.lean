module

public import ProofProject.SixNodeBoundarySingleNormalFixedReturn
public import ProofProject.FiveNodeCompletionTransverseUnforced
public import ProofProject.SixNodeFiveNodeFaceRootIncrementEstimate
public import ProofProject.SixNodeCompletionFaceCoefficientConcreteRecoveredSourceUpper
public import ProofProject.SixNodeSignedSourceHorizontalFace
public import ProofProject.SixNodeSignedEndpointMovingNormalDeletedFace

@[expose] public section


/-!
# Cubic-coordinate jets on the deleted-node faces

The passive-coordinate estimate needs more than exact fixedness on
a deleted face: the incoming canonical cubic must have the same complete
first variation after the two-block return. This module treats the
collision-safe five-node algebra used for that assertion.
-/

namespace ProofProject

noncomputable section

open Polynomial
open Filter
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- Five pointwise product identities between two monic cubics determine a
completed five-node nodal factor.  The missing root is allowed to collide
with a retained node; no resultant or root choice enters the argument. -/
theorem exists_fiveNodeCompletedNodal_factor_of_product_at_nodes
    {mu : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {P Q : ℝ[X]} {H : ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hprod : ∀ i : Fin 5, P.eval (mu i) * Q.eval (mu i) = H) :
    ∃ alpha : ℝ,
      P * Q = fiveNodeCompletedNodalPolynomial mu alpha + C H := by
  let D : ℝ[X] := Lagrange.nodal Finset.univ mu
  let T : ℝ[X] := P * Q - C H - D * X
  let c : ℝ := T.coeff 5
  let R : ℝ[X] := T - C c * D
  have hD : D.IsMonicOfDegree 5 := by
    refine ⟨?_, Lagrange.nodal_monic⟩
    simp [D, Lagrange.natDegree_nodal]
  have hDX : (D * X).IsMonicOfDegree 6 := by
    simpa using hD.mul (Polynomial.isMonicOfDegree_X ℝ)
  have hPQ : (P * Q).IsMonicOfDegree 6 := by
    simpa using hP.mul hQ
  have hCHdegree : (C H).natDegree < 6 := by
    rw [Polynomial.natDegree_C]
    omega
  have hPQCH : (P * Q - C H).IsMonicOfDegree 6 :=
    hPQ.sub hCHdegree
  have hTdegree : T.natDegree < 6 := by
    simpa only [T] using hPQCH.natDegree_sub_lt (by omega) hDX
  have hDcoeff : D.coeff 5 = 1 := by
    rw [← hD.natDegree_eq]
    exact hD.monic.coeff_natDegree
  have hRdegree : R.natDegree < 5 := by
    have hRle : R.natDegree ≤ 4 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have hn5 : 5 ≤ n := by omega
      by_cases heq : n = 5
      · subst n
        simp [R, c, hDcoeff]
      · have h6n : 6 ≤ n := by omega
        have hTzero : T.coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (hTdegree.trans_le h6n)
        have hDzero : D.coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (hD.natDegree_eq.symm ▸ (by omega : 5 < n))
        simp [R, hTzero, hDzero]
    omega
  have hReval (i : Fin 5) : R.eval (mu i) = 0 := by
    have hDzero : D.eval (mu i) = 0 := by
      simpa [D] using
        (Lagrange.eval_nodal_at_node
          (s := (Finset.univ : Finset (Fin 5)))
          (v := mu) (i := i) (Finset.mem_univ i))
    simp [R, T, c, hDzero, hprod i]
  have hRzero : R = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      R hmu hReval
    simpa using hRdegree
  refine ⟨-c, ?_⟩
  rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
  have hT : T = C c * D := sub_eq_zero.mp hRzero
  dsimp only [T] at hT
  dsimp only [D, c] at hT ⊢
  simp only [map_neg]
  linear_combination hT

/-- Deleting one recovered root and killing the affine normal at the other
root produces a completed five-node fixed sheet. This strengthens
the corresponding exact-return lemma by retaining the polynomial identity
needed for first-order cubic transport. -/
theorem exists_fiveNode_fixedSheet_of_deleted_root_single_normal_zero
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzero : w alpha = 0)
    (halpha : lam alpha = sigma)
    (hKfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hnormal : (sixNodeExplicitFactorNormal lam w).eval rho = 0) :
    ∃ completionRoot : ℝ,
      threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w) *
          threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
            (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
              (sixNodeFaceRestriction alpha w)) =
        fiveNodeCompletedNodalPolynomial
            (sixNodeFaceSpectrum alpha lam) completionRoot +
          C (threeStepWeightEnergy (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w)) := by
  let H := threeStepWeightEnergy lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam
    (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let D := sixNodeNodalPolynomial lam
  let D₅ := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha lam)
  let Lrho : ℝ[X] := X - C rho
  let Lsigma : ℝ[X] := X - C sigma
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  have hK : K.IsMonicOfDegree 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hK₁ : K₁.IsMonicOfDegree 2 := by
    simpa [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdetNext henergyNext
  have hfactor : K * P * Q =
      D * (K + U) + C H₁ * K₁ := by
    simpa [K, P, Q, D, U, H₁] using
      sixNode_explicit_factor_identity_of_regular
        hlam hdet henergy hdetNext henergyNext
  have hKfac : K = Lrho * Lsigma := by
    simpa [K, Lrho, Lsigma] using hKfactor
  have hDfac : D = Lsigma * D₅ := by
    simpa [D, D₅, Lsigma, halpha] using
      sixNodeNodalPolynomial_eq_face_mul alpha lam
  have hUroot : U.eval rho = 0 := by
    simpa [U] using hnormal
  have hUdiv : Lrho ∣ U := Polynomial.dvd_iff_isRoot.mpr hUroot
  obtain ⟨V, hV⟩ := hUdiv
  have hDU : D * U = K * (D₅ * V) := by
    calc
      D * U = (Lsigma * D₅) * (Lrho * V) := by rw [hDfac, hV]
      _ = (Lrho * Lsigma) * (D₅ * V) := by ring
      _ = K * (D₅ * V) := by rw [hKfac]
  have hdivScaled : K ∣ C H₁ * K₁ := by
    refine ⟨P * Q - D - D₅ * V, ?_⟩
    calc
      C H₁ * K₁ = K * P * Q - D * (K + U) := by
        rw [hfactor]
        ring
      _ = K * (P * Q - D - D₅ * V) := by
        rw [mul_add, hDU]
        ring
  have hunit : IsUnit (C H₁) := by
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      simpa [H₁] using henergyNext))
  have hdiv : K ∣ K₁ := hunit.dvd_mul_left.mp hdivScaled
  have hK₁eq : K₁ = K :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hK.monic hK₁.monic hdiv (by rw [hK.natDegree_eq, hK₁.natDegree_eq])
  have hcompleted : P * Q = D + D₅ * V + C H₁ := by
    apply mul_left_cancel₀ hK.monic.ne_zero
    calc
      K * (P * Q) = K * P * Q := by ring
      _ = D * (K + U) + C H₁ * K₁ := hfactor
      _ = K * (D + D₅ * V + C H₁) := by
        rw [hK₁eq, mul_add, hDU]
        ring
  have hproductFace (i : Fin 5) :
      P.eval (sixNodeFaceSpectrum alpha lam i) *
          Q.eval (sixNodeFaceSpectrum alpha lam i) = H₁ := by
    have hDzero : D.eval (sixNodeFaceSpectrum alpha lam i) = 0 := by
      simpa [D, sixNodeFaceSpectrum] using
        sixNodeNodalPolynomial_eval_node lam (alpha.succAbove i)
    have hD₅zero : D₅.eval (sixNodeFaceSpectrum alpha lam i) = 0 := by
      simpa [D₅] using
        (Lagrange.eval_nodal_at_node
          (s := (Finset.univ : Finset (Fin 5)))
          (v := sixNodeFaceSpectrum alpha lam)
          (i := i) (Finset.mem_univ i))
    have hi := congrArg
      (fun F : ℝ[X] ↦ F.eval (sixNodeFaceSpectrum alpha lam i)) hcompleted
    simp only [eval_mul, eval_add, eval_C] at hi
    rw [hDzero, hD₅zero, zero_mul, zero_add] at hi
    simpa using hi
  have hKQmonic : (K * Q).IsMonicOfDegree 5 := by
    simpa [Q] using hK.mul
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam w))
  have hKQdegree : (K * Q).degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hKQmonic.monic.ne_zero,
      hKQmonic.natDegree_eq]
    norm_num
  have hKQcoeff : (K * Q).coeff 5 = 1 := by
    rw [← hKQmonic.natDegree_eq]
    exact hKQmonic.monic.coeff_natDegree
  have hKQsum :
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i) = 1 := by
    have hlag := lagrange_six_coeff_five hlam hKQdegree
    calc
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, (K * Q).eval (lam i) *
            sixNodeNodalWeight lam i := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [eval_mul]
              ring
      _ = (K * Q).coeff 5 := hlag
      _ = 1 := hKQcoeff
  have hsumProduct :
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) = H := by
    calc
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, (H * sixNodeNodalWeight lam i *
            K.eval (lam i)) * Q.eval (lam i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [sixNode_explicit_recovery_identity_of_regular
                hlam hdet henergy i]
      _ = H * (∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = H := by rw [hKQsum, mul_one]
  have hweightedProduct (i : Fin 6) :
      w i * P.eval (lam i) * Q.eval (lam i) = w i * H₁ := by
    refine alpha.succAboveCases ?_ (fun j ↦ ?_) i
    · simp [hzero]
    · have hj := hproductFace j
      change w (alpha.succAbove j) *
          P.eval (lam (alpha.succAbove j)) *
            Q.eval (lam (alpha.succAbove j)) =
        w (alpha.succAbove j) * H₁
      calc
        w (alpha.succAbove j) * P.eval (lam (alpha.succAbove j)) *
              Q.eval (lam (alpha.succAbove j)) =
            w (alpha.succAbove j) *
              (P.eval (lam (alpha.succAbove j)) *
                Q.eval (lam (alpha.succAbove j))) := by ring
        _ = w (alpha.succAbove j) * H₁ := by
          rw [show P.eval (lam (alpha.succAbove j)) *
              Q.eval (lam (alpha.succAbove j)) = H₁ by
            simpa [sixNodeFaceSpectrum] using hj]
  have hsumProductH₁ :
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) = H₁ := by
    calc
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, w i * H₁ := by
            apply Finset.sum_congr rfl
            intro i _
            exact hweightedProduct i
      _ = H₁ * ∑ i : Fin 6, w i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = H₁ := by rw [hsum, mul_one]
  have hHeq : H₁ = H := hsumProductH₁.symm.trans hsumProduct
  have hPmonic : P.IsMonicOfDegree 3 := by
    simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree lam w
  have hQmonic : Q.IsMonicOfDegree 3 := by
    simpa [Q] using sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam w)
  obtain ⟨completionRoot, hfixedFace⟩ :=
    exists_fiveNodeCompletedNodal_factor_of_product_at_nodes
      (sixNodeFaceSpectrum_injective hlam alpha) hPmonic hQmonic
        (fun i ↦ by simpa [hHeq] using hproductFace i)
  refine ⟨completionRoot, ?_⟩
  have hmapZero : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hfaceMap : sixNodeFaceRestriction alpha
      (threeStepWeightMap lam w) =
        threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hPface : P = threeStepWeightPolynomial
      (sixNodeFaceSpectrum alpha lam) (sixNodeFaceRestriction alpha w) := by
    simpa [P, threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using
      threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero hzero
  have hQface : Q = threeStepWeightPolynomial
      (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)) := by
    have hraw :=
      threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
        (lam := lam) hmapZero
    rw [threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] at hraw
    simpa [Q, hfaceMap] using hraw
  have hHface : threeStepWeightEnergy (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha w) = H := by
    simpa [H] using
      (threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero).symm
  simpa [hPface, hQface, hHface] using hfixedFace

/-- Differentiating the exact deletion identity shows that the derivative
of the six-node return, restricted to a persistent face, is exactly the
derivative of the five-node return. -/
theorem sixNodeFaceRestriction_fderiv_threeStepWeightReturn
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hzero : w alpha = 0) (hzzero : z alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    sixNodeFaceRestriction alpha
        ((fderiv ℝ (threeStepWeightReturn lam) w) z) =
      (fderiv ℝ
        (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam))
        (sixNodeFaceRestriction alpha w))
          (sixNodeFaceRestriction alpha z) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let zf := sixNodeFaceRestriction alpha z
  let line : ℝ → Fin 6 → ℝ := fun s i ↦ w i + s * z i
  let linef : ℝ → Fin 5 → ℝ := fun s i ↦ wf i + s * zf i
  let restrict : (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ)
        (alpha.succAbove i)
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1 <;> simp
  have hlinef : HasDerivAt linef zf 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (wf i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (zf i)) using 1 <;> simp
  have hline0 : line 0 = w := by
    funext i
    simp [line]
  have hlinef0 : linef 0 = wf := by
    funext i
    simp [linef]
  have hreturn6 : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext).differentiableAt (by simp)
  have hcurve6 : HasDerivAt
      (fun s ↦ threeStepWeightReturn lam (line s))
      ((fderiv ℝ (threeStepWeightReturn lam) w) z) 0 := by
    have h := hreturn6.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
    simpa [Function.comp_def] using h
  have hleft : HasDerivAt
      (fun s ↦ restrict (threeStepWeightReturn lam (line s)))
      (restrict ((fderiv ℝ (threeStepWeightReturn lam) w) z)) 0 := by
    exact restrict.hasFDerivAt.comp_hasDerivAt 0 hcurve6
  have hzeroMap : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hfaceMap : sixNodeFaceRestriction alpha
      (threeStepWeightMap lam w) =
        threeStepWeightMap mu wf := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hdetFace : (finiteMomentGram 3 mu wf).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact hdet
  have henergyFace : threeStepWeightEnergy mu wf ≠ 0 := by
    rw [← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    exact henergy
  have hdetNextFace :
      (finiteMomentGram 3 mu (threeStepWeightMap mu wf)).det ≠ 0 := by
    rw [← hfaceMap,
      ← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroMap]
    exact hdetNext
  have henergyNextFace :
      threeStepWeightEnergy mu (threeStepWeightMap mu wf) ≠ 0 := by
    rw [← hfaceMap,
      ← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroMap]
    exact henergyNext
  have hreturn5 : DifferentiableAt ℝ (threeStepWeightReturn mu) wf :=
    (contDiffAt_threeStepWeightReturn
      mu hdetFace henergyFace hdetNextFace henergyNextFace).differentiableAt
        (by simp)
  have hcurve5 : HasDerivAt
      (fun s ↦ threeStepWeightReturn mu (linef s))
      ((fderiv ℝ (threeStepWeightReturn mu) wf) zf) 0 := by
    have h := hreturn5.hasFDerivAt.comp_hasDerivAt_of_eq 0 hlinef hlinef0.symm
    simpa [Function.comp_def] using h
  have hcurves :
      (fun s ↦ restrict (threeStepWeightReturn lam (line s))) =
        (fun s ↦ threeStepWeightReturn mu (linef s)) := by
    funext s i
    have hlineZero : line s alpha = 0 := by
      simp [line, hzero, hzzero]
    change threeStepWeightReturn lam (line s) (alpha.succAbove i) = _
    rw [threeStepWeightReturn_sixNode_face hlineZero i]
    congr 2
  rw [hcurves] at hleft
  have hderiv := hleft.unique hcurve5
  change
    (fun i ↦ (fderiv ℝ (threeStepWeightReturn lam) w) z
        (alpha.succAbove i)) = _
  simpa [restrict, mu, wf, zf] using hderiv

/-- The deleted return coordinate has zero first variation along every
tangent that remains in the deleted face. -/
theorem fderiv_threeStepWeightReturn_deleted_eq_zero
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hzero : w alpha = 0) (hzzero : z alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    (fderiv ℝ (threeStepWeightReturn lam) w z) alpha = 0 := by
  let line : ℝ → Fin 6 → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1 <;> simp
  have hline0 : line 0 = w := by
    funext i
    simp [line]
  have hreturn : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn
      lam hdet henergy hdetNext henergyNext).differentiableAt (by simp)
  have hcurve : HasDerivAt
      (fun s ↦ threeStepWeightReturn lam (line s))
      ((fderiv ℝ (threeStepWeightReturn lam) w) z) 0 := by
    have h := hreturn.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
    simpa [Function.comp_def] using h
  let evalAlpha : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) alpha
  have hcoord : HasDerivAt
      (fun s ↦ threeStepWeightReturn lam (line s) alpha)
      ((fderiv ℝ (threeStepWeightReturn lam) w z) alpha) 0 := by
    have hraw := evalAlpha.hasFDerivAt.comp_hasDerivAt 0 hcurve
    change HasDerivAt
      (fun s ↦ threeStepWeightReturn lam (line s) alpha)
      ((fderiv ℝ (threeStepWeightReturn lam) w z) alpha) 0 at hraw
    exact hraw
  have heq : (fun s ↦ threeStepWeightReturn lam (line s) alpha) =
      fun _ ↦ 0 := by
    funext s
    apply threeStepWeightReturn_zero_of_zero
    simp [line, hzero, hzzero]
  rw [heq] at hcoord
  exact hcoord.unique (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))

/-- On the single-normal deleted-face fixed sheet, the incoming canonical
cubic has the same first variation after the exact two-block return in
every tangent direction preserving the deleted coordinate. -/
theorem sixNode_cubicVariation_return_eq_of_deleted_root_single_normal_zero
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzero : w alpha = 0) (hzzero : z alpha = 0)
    (halpha : lam alpha = sigma)
    (hKfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hnormal : (sixNodeExplicitFactorNormal lam w).eval rho = 0) :
    threeStepWeightPolynomialVariation lam w
        ((fderiv ℝ (threeStepWeightReturn lam) w) z) =
      threeStepWeightPolynomialVariation lam w z := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let zf := sixNodeFaceRestriction alpha z
  let zReturn := (fderiv ℝ (threeStepWeightReturn lam) w) z
  obtain ⟨completionRoot, hfixedFace⟩ :=
    exists_fiveNode_fixedSheet_of_deleted_root_single_normal_zero
      hlam hdet henergy hdetNext henergyNext hsum hzero halpha hKfactor
        hnormal
  have hzeroMap : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hfaceMap : sixNodeFaceRestriction alpha
      (threeStepWeightMap lam w) = threeStepWeightMap mu wf := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hdetFace : (finiteMomentGram 3 mu wf).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact hdet
  have henergyFace : threeStepWeightEnergy mu wf ≠ 0 := by
    rw [← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    exact henergy
  have hdetNextFace :
      (finiteMomentGram 3 mu (threeStepWeightMap mu wf)).det ≠ 0 := by
    rw [← hfaceMap,
      ← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroMap]
    exact hdetNext
  have henergyNextFace :
      threeStepWeightEnergy mu (threeStepWeightMap mu wf) ≠ 0 := by
    rw [← hfaceMap,
      ← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroMap]
    exact henergyNext
  have hsumFace : ∑ i : Fin 5, wf i = 1 := by
    calc
      ∑ i : Fin 5, wf i = ∑ i : Fin 6, w i := by
        symm
        simpa [wf, sixNodeFaceRestriction] using
          sum_fin_six_eq_face_of_eq_zero alpha w hzero
      _ = 1 := hsum
  have hrestrict : sixNodeFaceRestriction alpha zReturn =
      (fderiv ℝ (threeStepWeightReturn mu) wf) zf := by
    simpa [mu, wf, zf, zReturn] using
      sixNodeFaceRestriction_fderiv_threeStepWeightReturn
        hzero hzzero hdet henergy hdetNext henergyNext
  have hzReturnZero : zReturn alpha = 0 := by
    simpa [zReturn] using fderiv_threeStepWeightReturn_deleted_eq_zero
      hzero hzzero hdet henergy hdetNext henergyNext
  have hfive := fiveNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
    hdetFace henergyFace hdetNextFace henergyNextFace hsumFace hfixedFace
      (z := zf)
  calc
    threeStepWeightPolynomialVariation lam w zReturn =
        threeStepWeightPolynomialVariation mu wf
          (sixNodeFaceRestriction alpha zReturn) := by
            simpa [mu, wf] using
              threeStepWeightPolynomialVariation_sixNode_eq_face
                hzero hzReturnZero hdet
    _ = threeStepWeightPolynomialVariation mu wf
          ((fderiv ℝ (threeStepWeightReturn mu) wf) zf) := by
            rw [hrestrict]
    _ = threeStepWeightPolynomialVariation mu wf zf := hfive
    _ = threeStepWeightPolynomialVariation lam w z := by
          symm
          simpa [mu, wf, zf] using
            threeStepWeightPolynomialVariation_sixNode_eq_face
              hzero hzzero hdet

/-- Coordinate form of the preceding polynomial identity.  If a smooth
weight chart is tangent to the deleted face, then every incoming-cubic
coefficient has zero value and zero full first jet after subtracting its
two-block return. -/
theorem cubicCoefficientDrift_comp_zeroJets_of_deleted_root_single_normal_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam w : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    {W : E → Fin 6 → ℝ} {x : E}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzero : w alpha = 0)
    (halpha : lam alpha = sigma)
    (hKfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hnormal : (sixNodeExplicitFactorNormal lam w).eval rho = 0)
    (hWx : W x = w) (hWDiff : DifferentiableAt ℝ W x)
    (hWtangent : ∀ v : E, (fderiv ℝ W x v) alpha = 0)
    (j : Fin 3) :
    let driftWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
      (sixNodeCanonicalCubic lam (threeStepWeightReturn lam u)).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam u).coeff (j : ℕ)
    driftWeight (W x) = 0 ∧
      fderiv ℝ (driftWeight ∘ W) x = 0 := by
  subst w
  let driftWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    (sixNodeCanonicalCubic lam (threeStepWeightReturn lam u)).coeff (j : ℕ) -
      (sixNodeCanonicalCubic lam u).coeff (j : ℕ)
  have hreturn : threeStepWeightReturn lam (W x) = W x :=
    threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
      hlam hdet henergy hdetNext henergyNext hsum hzero halpha hKfactor
        hnormal
  have hcurrentDiff : DifferentiableAt ℝ
      (fun u : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam u).coeff (j : ℕ))
      (W x) :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet (j : ℕ)).differentiableAt
      (by simp)
  have hreturnDiff : DifferentiableAt ℝ
      (threeStepWeightReturn lam) (W x) :=
    (contDiffAt_threeStepWeightReturn lam hdet henergy hdetNext henergyNext)
      |>.differentiableAt (by simp)
  have hreturnedCoeffDiff : DifferentiableAt ℝ
      (fun u : Fin 6 → ℝ ↦
        (sixNodeCanonicalCubic lam (threeStepWeightReturn lam u)).coeff
          (j : ℕ)) (W x) := by
    have hout : DifferentiableAt ℝ
        (fun u : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam u).coeff
          (j : ℕ)) (threeStepWeightReturn lam (W x)) := by
      rw [hreturn]
      exact hcurrentDiff
    exact hout.comp (W x) hreturnDiff
  have hdriftDiff : DifferentiableAt ℝ driftWeight (W x) :=
    hreturnedCoeffDiff.sub hcurrentDiff
  constructor
  · simp [driftWeight, hreturn]
  · apply ContinuousLinearMap.ext
    intro v
    have hvariation :=
      sixNode_cubicVariation_return_eq_of_deleted_root_single_normal_zero
        hlam hdet henergy hdetNext henergyNext hsum hzero
          (hWtangent v) halpha hKfactor hnormal
    have hcoeff := congrArg
      (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ)) hvariation
    have hchain :
        fderiv ℝ (fun u : Fin 6 → ℝ ↦
          (sixNodeCanonicalCubic lam
            (threeStepWeightReturn lam u)).coeff (j : ℕ)) (W x) =
          fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) (W x) ∘L
            fderiv ℝ (threeStepWeightReturn lam) (W x) := by
      have hout : DifferentiableAt ℝ
          (fun u : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam u).coeff
            (j : ℕ)) (threeStepWeightReturn lam (W x)) := by
        rw [hreturn]
        exact hcurrentDiff
      have hraw := fderiv_comp (W x) hout hreturnDiff
      rw [hreturn] at hraw
      simpa only [Function.comp_def] using hraw
    have hcoeff' :
        (fderiv ℝ (fun u : Fin 6 → ℝ ↦
          (sixNodeCanonicalCubic lam
            (threeStepWeightReturn lam u)).coeff (j : ℕ)) (W x))
              (fderiv ℝ W x v) =
          (fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) (W x))
              (fderiv ℝ W x v) := by
      rw [hchain]
      simp only [ContinuousLinearMap.comp_apply]
      fin_cases j <;>
        simpa [threeStepWeightPolynomialVariation,
          threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using hcoeff
    rw [show fderiv ℝ (driftWeight ∘ W) x =
        fderiv ℝ driftWeight (W x) ∘L fderiv ℝ W x by
          rw [fderiv_comp x hdriftDiff hWDiff]]
    rw [show fderiv ℝ driftWeight (W x) =
        fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
              (threeStepWeightReturn lam u)).coeff (j : ℕ)) (W x) -
          fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) (W x) by
          exact fderiv_sub hreturnedCoeffDiff hcurrentDiff]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, hcoeff', sub_self,
      zero_apply]

/-! ## The doubly deleted face -/

/-- With two distinct deleted nodes, the six-node problem is a five-node
problem with one zero weight, so the complete two-block return is exactly
the identity. -/
theorem threeStepWeightReturn_eq_self_of_two_deleted_nodes
    {lam w : Fin 6 → ℝ} {alpha beta : Fin 6}
    (hlam : Function.Injective lam) (hab : alpha ≠ beta)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzeroAlpha : w alpha = 0) (hzeroBeta : w beta = 0) :
    threeStepWeightReturn lam w = w := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hab.symm
  have hzeroMap : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzeroAlpha
  have hfaceMap : sixNodeFaceRestriction alpha
      (threeStepWeightMap lam w) = threeStepWeightMap mu wf := by
    funext i
    exact threeStepWeightMap_sixNode_face hzeroAlpha i
  have hdetFace : (finiteMomentGram 3 mu wf).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroAlpha]
    exact hdet
  have henergyFace : threeStepWeightEnergy mu wf ≠ 0 := by
    rw [← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      hzeroAlpha]
    exact henergy
  have hdetNextFace :
      (finiteMomentGram 3 mu (threeStepWeightMap mu wf)).det ≠ 0 := by
    rw [← hfaceMap,
      ← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroMap]
    exact hdetNext
  have henergyNextFace :
      threeStepWeightEnergy mu (threeStepWeightMap mu wf) ≠ 0 := by
    rw [← hfaceMap,
      ← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroMap]
    exact henergyNext
  have hsumFace : ∑ i : Fin 5, wf i = 1 := by
    calc
      ∑ i : Fin 5, wf i = ∑ i : Fin 6, w i := by
        symm
        simpa [wf, sixNodeFaceRestriction] using
          sum_fin_six_eq_face_of_eq_zero alpha w hzeroAlpha
      _ = 1 := hsum
  have hzeroFace : wf j = 0 := by
    change w (alpha.succAbove j) = 0
    rw [hj]
    exact hzeroBeta
  have hreturnFace : threeStepWeightReturn mu wf = wf :=
    fiveNode_threeStepWeightReturn_eq_self_of_regular_zeroWeight
      (sixNodeFaceSpectrum_injective hlam alpha) j hdetFace henergyFace
        hdetNextFace henergyNextFace hsumFace hzeroFace
  funext i
  refine alpha.succAboveCases ?_ (fun k ↦ ?_) i
  · simpa [hzeroAlpha] using
      (threeStepWeightReturn_sixNode_deleted (lam := lam) hzeroAlpha)
  · rw [threeStepWeightReturn_sixNode_face hzeroAlpha k, hreturnFace]
    rfl

/-- The derivative of the return is the identity in every probability
tangent direction preserving both deleted coordinates. -/
theorem fderiv_threeStepWeightReturn_eq_self_of_two_deleted_nodes
    {lam w z : Fin 6 → ℝ} {alpha beta : Fin 6}
    (hlam : Function.Injective lam) (hab : alpha ≠ beta)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hzeroAlpha : w alpha = 0) (hzeroBeta : w beta = 0)
    (hzAlpha : z alpha = 0) (hzBeta : z beta = 0) :
    (fderiv ℝ (threeStepWeightReturn lam) w) z = z := by
  let line := sixNodeAffineWeightLine w z
  have hregular := eventually_sixNodeAffineWeightLine_regular_denominators
    (z := z) hdet henergy hdetNext henergyNext
  have hsumLine (s : ℝ) : ∑ i : Fin 6, line s i = 1 := by
    calc
      ∑ i : Fin 6, line s i =
          (∑ i : Fin 6, w i) + ∑ i : Fin 6, s * z i := by
            simp [line, sixNodeAffineWeightLine, Finset.sum_add_distrib]
      _ = (∑ i : Fin 6, w i) + s * ∑ i : Fin 6, z i := by
            rw [Finset.mul_sum]
      _ = 1 := by rw [hsum, hzsum, mul_zero, add_zero]
  have hzeroAlphaLine (s : ℝ) : line s alpha = 0 := by
    simp [line, sixNodeAffineWeightLine, hzeroAlpha, hzAlpha]
  have hzeroBetaLine (s : ℝ) : line s beta = 0 := by
    simp [line, sixNodeAffineWeightLine, hzeroBeta, hzBeta]
  have heq :
      (fun s ↦ threeStepWeightReturn lam (line s)) =ᶠ[nhds 0] line := by
    filter_upwards [hregular] with s hreg
    exact threeStepWeightReturn_eq_self_of_two_deleted_nodes
      hlam hab hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 (hsumLine s)
        (hzeroAlphaLine s) (hzeroBetaLine s)
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam hdet henergy hdetNext henergyNext)
      |>.differentiableAt (by simp)
  have hcurve : HasDerivAt
      (fun s ↦ threeStepWeightReturn lam (line s))
      ((fderiv ℝ (threeStepWeightReturn lam) w) z) 0 := by
    have h := hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_sixNodeAffineWeightLine w z)
      (sixNodeAffineWeightLine_zero w z).symm
    simpa [line, Function.comp_def] using h
  have hcurve' := hcurve.congr_of_eventuallyEq heq.symm
  exact hcurve'.unique (by
    simpa [line] using hasDerivAt_sixNodeAffineWeightLine w z)

/-- Every incoming-cubic coefficient therefore has zero value and zero
full first jet in a smooth probability chart tangent to the doubly deleted
face. -/
theorem cubicCoefficientDrift_comp_zeroJets_of_two_deleted_nodes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam w : Fin 6 → ℝ} {alpha beta : Fin 6}
    {W : E → Fin 6 → ℝ} {x : E}
    (hlam : Function.Injective lam) (hab : alpha ≠ beta)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzeroAlpha : w alpha = 0) (hzeroBeta : w beta = 0)
    (hWx : W x = w) (hWDiff : DifferentiableAt ℝ W x)
    (hWtangentAlpha : ∀ v : E, (fderiv ℝ W x v) alpha = 0)
    (hWtangentBeta : ∀ v : E, (fderiv ℝ W x v) beta = 0)
    (hWtangentSum : ∀ v : E, ∑ i : Fin 6, (fderiv ℝ W x v) i = 0)
    (j : Fin 3) :
    let driftWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
      (sixNodeCanonicalCubic lam (threeStepWeightReturn lam u)).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam u).coeff (j : ℕ)
    driftWeight (W x) = 0 ∧ fderiv ℝ (driftWeight ∘ W) x = 0 := by
  subst w
  let driftWeight : (Fin 6 → ℝ) → ℝ := fun u ↦
    (sixNodeCanonicalCubic lam (threeStepWeightReturn lam u)).coeff (j : ℕ) -
      (sixNodeCanonicalCubic lam u).coeff (j : ℕ)
  have hreturn : threeStepWeightReturn lam (W x) = W x :=
    threeStepWeightReturn_eq_self_of_two_deleted_nodes
      hlam hab hdet henergy hdetNext henergyNext hsum hzeroAlpha hzeroBeta
  have hcurrentDiff : DifferentiableAt ℝ
      (fun u : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam u).coeff (j : ℕ))
      (W x) :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet (j : ℕ)).differentiableAt
      (by simp)
  have hreturnDiff : DifferentiableAt ℝ
      (threeStepWeightReturn lam) (W x) :=
    (contDiffAt_threeStepWeightReturn lam hdet henergy hdetNext henergyNext)
      |>.differentiableAt (by simp)
  have hreturnedCoeffDiff : DifferentiableAt ℝ
      (fun u : Fin 6 → ℝ ↦
        (sixNodeCanonicalCubic lam (threeStepWeightReturn lam u)).coeff
          (j : ℕ)) (W x) := by
    have hout : DifferentiableAt ℝ
        (fun u : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam u).coeff
          (j : ℕ)) (threeStepWeightReturn lam (W x)) := by
      rw [hreturn]
      exact hcurrentDiff
    exact hout.comp (W x) hreturnDiff
  have hdriftDiff : DifferentiableAt ℝ driftWeight (W x) :=
    hreturnedCoeffDiff.sub hcurrentDiff
  constructor
  · simp [hreturn]
  · apply ContinuousLinearMap.ext
    intro v
    have hreturnDeriv :
        (fderiv ℝ (threeStepWeightReturn lam) (W x))
            (fderiv ℝ W x v) = fderiv ℝ W x v :=
      fderiv_threeStepWeightReturn_eq_self_of_two_deleted_nodes
        hlam hab hdet henergy hdetNext henergyNext hsum (hWtangentSum v)
          hzeroAlpha hzeroBeta (hWtangentAlpha v) (hWtangentBeta v)
    have hchain :
        fderiv ℝ (fun u : Fin 6 → ℝ ↦
          (sixNodeCanonicalCubic lam
            (threeStepWeightReturn lam u)).coeff (j : ℕ)) (W x) =
          fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) (W x) ∘L
            fderiv ℝ (threeStepWeightReturn lam) (W x) := by
      have hout : DifferentiableAt ℝ
          (fun u : Fin 6 → ℝ ↦ (sixNodeCanonicalCubic lam u).coeff
            (j : ℕ)) (threeStepWeightReturn lam (W x)) := by
        rw [hreturn]
        exact hcurrentDiff
      have hraw := fderiv_comp (W x) hout hreturnDiff
      rw [hreturn] at hraw
      simpa only [Function.comp_def] using hraw
    have hcoeff :
        (fderiv ℝ (fun u : Fin 6 → ℝ ↦
          (sixNodeCanonicalCubic lam
            (threeStepWeightReturn lam u)).coeff (j : ℕ)) (W x))
              (fderiv ℝ W x v) =
          (fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) (W x))
              (fderiv ℝ W x v) := by
      rw [hchain]
      simp only [ContinuousLinearMap.comp_apply, hreturnDeriv]
    rw [show fderiv ℝ (driftWeight ∘ W) x =
        fderiv ℝ driftWeight (W x) ∘L fderiv ℝ W x by
          rw [fderiv_comp x hdriftDiff hWDiff]]
    rw [show fderiv ℝ driftWeight (W x) =
        fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam
              (threeStepWeightReturn lam u)).coeff (j : ℕ)) (W x) -
          fderiv ℝ (fun u : Fin 6 → ℝ ↦
            (sixNodeCanonicalCubic lam u).coeff (j : ℕ)) (W x) by
          exact fderiv_sub hreturnedCoeffDiff hcurrentDiff]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, hcoeff, sub_self,
      zero_apply]

/-! ## Tangency of the concrete signed chart to its deleted faces -/

/-- At `p = 0`, every first-order variation of the squared-weight chart
stays in the `gamma`-deleted face. -/
theorem fderiv_sixNodeUpperFaceCoefficientCurrentWeight_gamma_eq_zero_of_p_eq_zero
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta} (hp : x.1.2 = 0)
    (v : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    (fderiv ℝ
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot) x v) gamma = 0 := by
  let W := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let pack : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun q ↦ (q.1.1, (q.1.2, q.2))
  have hpack : Differentiable ℝ pack := by
    dsimp only [pack]
    fun_prop
  have hWDiff : Differentiable ℝ W := by
    have hout := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    intro q
    exact (hout (pack q)).comp q (hpack q)
  have hWxZero : W x gamma = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (pack x)
    simpa [W, pack, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hp] using hcoord
  have hmin : IsLocalMin (fun q ↦ W q gamma) x := by
    filter_upwards [] with q
    rw [hWxZero]
    have hcoord := sixNodeSignedEndpointWeight_gamma
      hbaseGamma hgb hgp (pack q)
    rw [show W q gamma = q.1.2 ^ 2 by
      simpa [W, pack, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack] using hcoord]
    exact sq_nonneg _
  have hscalar : fderiv ℝ (fun q ↦ W q gamma) x = 0 :=
    hmin.fderiv_eq_zero
  have happ := congrArg (fun L ↦ L v)
    (fderiv_apply (hWDiff x) gamma)
  rw [hscalar] at happ
  simpa only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, zero_apply] using happ.symm

/-- At `y = 0`, every first-order variation of the squared-weight chart
stays in the `beta`-deleted face. -/
theorem fderiv_sixNodeUpperFaceCoefficientCurrentWeight_beta_eq_zero_of_y_eq_zero
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hbaseBeta : base beta = 0) (hgb : gamma ≠ beta)
    (hbp : beta ≠ pivot)
    {x : SixNodeUpperFaceCoefficientConcreteChart gamma beta} (hy : x.2 = 0)
    (v : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    (fderiv ℝ
      (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot) x v) beta = 0 := by
  let W := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let pack : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun q ↦ (q.1.1, (q.1.2, q.2))
  have hpack : Differentiable ℝ pack := by
    dsimp only [pack]
    fun_prop
  have hWDiff : Differentiable ℝ W := by
    have hout := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    intro q
    exact (hout (pack q)).comp q (hpack q)
  have hWxZero : W x beta = 0 := by
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (pack x)
    simpa [W, pack, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack, hy] using hcoord
  have hmin : IsLocalMin (fun q ↦ W q beta) x := by
    filter_upwards [] with q
    rw [hWxZero]
    have hcoord := sixNodeSignedEndpointWeight_beta
      hbaseBeta hgb hbp (pack q)
    rw [show W q beta = q.2 ^ 2 by
      simpa [W, pack, sixNodeUpperFaceCoefficientCurrentWeight,
        sixNodeUpperFaceCoefficientLowerRawPoint,
        sixNodeSignedEndpointLowerRawColonPack] using hcoord]
    exact sq_nonneg _
  have hscalar : fderiv ℝ (fun q ↦ W q beta) x = 0 :=
    hmin.fderiv_eq_zero
  have happ := congrArg (fun L ↦ L v)
    (fderiv_apply (hWDiff x) beta)
  rw [hscalar] at happ
  simpa only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, zero_apply] using happ.symm

/-- Every first-order variation of the signed chart has total mass zero. -/
theorem sum_fderiv_sixNodeUpperFaceCoefficientCurrentWeight_eq_zero
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hsum : ∑ i : Fin 6, base i = 1)
    (x v : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    ∑ i : Fin 6,
      (fderiv ℝ
        (sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot) x v) i = 0 := by
  let W := sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
  let pack : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun q ↦ (q.1.1, (q.1.2, q.2))
  have hpack : Differentiable ℝ pack := by
    dsimp only [pack]
    fun_prop
  have hWDiff : Differentiable ℝ W := by
    have hout := (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
    intro q
    exact (hout (pack q)).comp q (hpack q)
  have hsumFun : (fun q ↦ ∑ i : Fin 6, W q i) = fun _ ↦ (1 : ℝ) := by
    funext q
    simpa [W, pack, sixNodeUpperFaceCoefficientCurrentWeight,
      sixNodeUpperFaceCoefficientLowerRawPoint,
      sixNodeSignedEndpointLowerRawColonPack] using
        sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (pack q)
  have hsumDerivative :
      fderiv ℝ (fun q ↦ ∑ i : Fin 6, W q i) x = 0 := by
    rw [hsumFun]
    simp
  have hcoordDiff (i : Fin 6) : DifferentiableAt ℝ
      (fun q ↦ W q i) x := by
    change DifferentiableAt ℝ ((fun u : Fin 6 → ℝ ↦ u i) ∘ W) x
    exact (differentiableAt_apply i _).comp x (hWDiff x)
  have hsumMaps :
      (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) x) = 0 := by
    rw [← fderiv_fun_sum (u := (Finset.univ : Finset (Fin 6)))
      (fun i _ ↦ hcoordDiff i)]
    simpa only [Finset.sum_apply] using hsumDerivative
  calc
    ∑ i : Fin 6, (fderiv ℝ W x v) i =
        ∑ i : Fin 6, (fderiv ℝ (fun q ↦ W q i) x) v := by
          apply Finset.sum_congr rfl
          intro i _
          have happ := congrArg (fun L ↦ L v) (fderiv_apply (hWDiff x) i)
          simpa only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply] using happ.symm
    _ = (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) x) v := by simp
    _ = 0 := by rw [hsumMaps]; simp

end

end ProofProject
