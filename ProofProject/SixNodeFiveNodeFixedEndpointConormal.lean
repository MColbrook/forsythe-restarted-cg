module

public import ProofProject.SixNodeFiveNodeBoundaryUvarovSpecialization
public import ProofProject.SixNodeBoundaryFactorCoordinates
public import ProofProject.FiveNodeRegularizedQuotientResponse

@[expose] public section


/-!
# The fixed-endpoint six-to-five conormal incidence

This module proves the differential identity in six-node normal form on a deleted support
face. The deleted spectral node must be the *other* root of the recovered
quadratic: `lam alpha = sigma` for the lower-pivot statement and
`lam alpha = rho` for the reflected upper-pivot statement.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Exact deletion identities for the nodal polynomial -/

/-- Deleting one coordinate factors the six-node nodal sextic by the
corresponding linear factor. -/
theorem sixNodeNodalPolynomial_eq_face_mul
    (alpha : Fin 6) (lam : Fin 6 → ℝ) :
    sixNodeNodalPolynomial lam =
      (Polynomial.X - Polynomial.C (lam alpha)) *
        Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha lam) := by
  unfold sixNodeNodalPolynomial Lagrange.nodal sixNodeFaceSpectrum
  rw [Fin.prod_univ_succAbove]

/-- The retained five-node nodal weight is the six-node nodal weight times
the deleted spectral gap. -/
theorem fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (alpha : Fin 6) (i : Fin 5) :
    fiveNodeNodalWeight (sixNodeFaceSpectrum alpha lam) i =
      (sixNodeFaceSpectrum alpha lam i - lam alpha) *
        sixNodeNodalWeight lam (alpha.succAbove i) := by
  let x := sixNodeFaceSpectrum alpha lam i
  let D5 := Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha lam)
  have hfactor := sixNodeNodalPolynomial_eq_face_mul alpha lam
  have hroot : D5.eval x = 0 := by
    simpa [D5, x] using
      (Lagrange.eval_nodal_at_node
        (s := (Finset.univ : Finset (Fin 5)))
        (v := sixNodeFaceSpectrum alpha lam)
        (i := i) (Finset.mem_univ i))
  have hgap : x - lam alpha ≠ 0 := by
    apply sub_ne_zero.mpr
    exact hlam.ne (Fin.succAbove_ne alpha i)
  have hderiv := congrArg
    (Polynomial.derivative : Polynomial ℝ → Polynomial ℝ) hfactor
  have heval := congrArg (fun P : Polynomial ℝ ↦ P.eval x) hderiv
  have hderivEq :
      (Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x =
        (x - lam alpha) * (Polynomial.derivative D5).eval x := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      one_mul] at heval
    rw [hroot, zero_add] at heval
    simpa [x, D5] using heval
  rw [fiveNodeNodalWeight, sixNodeNodalWeight,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i),
    Lagrange.nodalWeight_eq_eval_derivative_nodal
      (Finset.mem_univ (alpha.succAbove i))]
  change ((Polynomial.derivative D5).eval x)⁻¹ =
    (x - lam alpha) *
      ((Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x)⁻¹
  rw [hderivEq]
  field_simp [hgap]

/-- Six nodal weights annihilate every polynomial of degree at most four. -/
theorem sixNode_nodalWeight_eval_sum_zero_of_natDegree_le_four
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {R : ℝ[X]} (hR : R.natDegree ≤ 4) :
    ∑ i : Fin 6, sixNodeNodalWeight lam i * R.eval (lam i) = 0 := by
  have hnat : R.natDegree < 6 := hR.trans_lt (by omega)
  have hdeg : R.degree < (6 : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnat)
  have hinterp := lagrange_six_coeff_five hlam hdeg
  have hcoeff : R.coeff 5 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  rw [hcoeff] at hinterp
  simpa [sixNodeNodalWeight, mul_comm] using hinterp

/-! ## Boundary-safe polynomial first variations -/

/-- Coefficientwise cubic differentiation commutes with deleting a
coordinate whose base value and tangent both vanish. -/
theorem threeStepWeightPolynomialVariation_sixNode_eq_face
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6}
    (hzero : w alpha = 0) (hzzero : z alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightPolynomialVariation lam w z =
      threeStepWeightPolynomialVariation
        (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceRestriction alpha z) := by
  apply Polynomial.funext
  intro t
  have hdetFace :
      (finiteMomentGram 3 (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact hdet
  have hsix := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := lam) (w := w) (z := z) hdet t
  have hfive := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := sixNodeFaceSpectrum alpha lam)
    (w := sixNodeFaceRestriction alpha w)
    (z := sixNodeFaceRestriction alpha z) hdetFace t
  have hcurves :
      (fun s : ℝ ↦
        (threeStepWeightPolynomial lam
          (fun i ↦ w i + s * z i)).eval t) =
      (fun s : ℝ ↦
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (fun i ↦ sixNodeFaceRestriction alpha w i +
            s * sixNodeFaceRestriction alpha z i)).eval t) := by
    funext s
    have hlineZero : (fun i ↦ w i + s * z i) alpha = 0 := by
      simp [hzero, hzzero]
    rw [threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
      hlineZero]
    congr 2
  rw [hcurves] at hsix
  exact hsix.unique hfive

/-- Multiplying both numerator and monic divisor by the same monic
polynomial does not change the monic quotient. -/
theorem mul_divByMonic_mul_cancel
    {L D G : ℝ[X]} (hL : L.Monic) (hD : D.Monic) :
    (L * G) /ₘ (L * D) = G /ₘ D := by
  let T := G /ₘ D
  let R := G %ₘ D
  have hfactor : L * G = (L * D) * T + L * R := by
    calc
      L * G = L * (R + D * T) := by
        rw [Polynomial.modByMonic_add_div]
      _ = (L * D) * T + L * R := by ring
  have hdegree : (L * R).degree < (L * D).degree := by
    by_cases hRzero : R = 0
    · rw [hRzero, mul_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr
        (Polynomial.degree_ne_bot.mpr (mul_ne_zero hL.ne_zero hD.ne_zero))
    · have hrem := Polynomial.degree_modByMonic_lt G hD
      have hremNat : R.natDegree < D.natDegree := by
        rw [Polynomial.degree_eq_natDegree hRzero,
          Polynomial.degree_eq_natDegree hD.ne_zero] at hrem
        exact_mod_cast hrem
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hL.ne_zero hRzero),
        Polynomial.degree_eq_natDegree (mul_ne_zero hL.ne_zero hD.ne_zero),
        Polynomial.natDegree_mul hL.ne_zero hRzero,
        Polynomial.natDegree_mul hL.ne_zero hD.ne_zero]
      exact_mod_cast Nat.add_lt_add_left hremNat L.natDegree
  exact (Polynomial.div_modByMonic_unique T (L * R) (hL.mul hD)
    ⟨by rw [add_comm]; exact hfactor.symm, hdegree⟩).1

/-! ## The differentiated fixed factor identity -/

/-- Boundary-regular fixed-sheet factor identity, in polynomial rather than
pointwise form. -/
theorem sixNode_fixedSheet_factor_directional_identity_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeMonicQuadraticDirectionalVariation
            (sixNodeExplicitRecoveredQuadratic lam) w z +
        sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeCubicDirectionalVariation
                (sixNodeCanonicalCubic lam) w z *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
            sixNodeCanonicalCubic lam w *
              sixNodeCubicDirectionalVariation
                (fun v ↦ sixNodeCanonicalCubic lam
                  (threeStepWeightMap lam v)) w z) =
      sixNodeNodalPolynomial lam *
          sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z +
        Polynomial.C
            ((fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
              (threeStepWeightMap lam v)) w) z) *
          sixNodeExplicitRecoveredQuadratic lam w +
        Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeMonicQuadraticDirectionalVariation
            (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
              (threeStepWeightMap lam v)) w z := by
  obtain ⟨hHnext, hKnext, _hU⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  apply Polynomial.funext
  intro t
  have ht := sixNode_explicit_factor_directional_identity_of_regular
    (z := z) hlam hdet henergy hdetNext henergyNext t
  have hfixedEval := congrArg (fun F : Polynomial ℝ ↦ F.eval t) hfixed
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    at ht hfixedEval ⊢
  rw [hHnext, hKnext] at ht
  linear_combination ht -
    (sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w z).eval t * hfixedEval

/-! ## six-node normal form as a differential conormal identity -/

/-- Lower-pivot fixed-endpoint incidence.  The tangent stays in the deleted
face, and the deleted node is the upper root `sigma`. -/
theorem fderiv_fiveNodeCanonicalRegularNormal_face_eq_lowerFactorNormal_regularized
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (halpha : lam alpha = sigma)
    (hzero : w alpha = 0) (hzzero : z alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)) :
    (fderiv ℝ
        (fiveNodeCanonicalRegularNormal (sixNodeFaceSpectrum alpha lam))
        (sixNodeFaceRestriction alpha w))
          (sixNodeFaceRestriction alpha z) =
      (-(sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval rho /
          threeStepWeightEnergy lam w) *
        (sixNodeAffinePolynomialDirectionalVariation
          (sixNodeExplicitFactorNormal lam) w z).eval rho := by
  let lam5 := sixNodeFaceSpectrum alpha lam
  let w5 := sixNodeFaceRestriction alpha w
  let z5 := sixNodeFaceRestriction alpha z
  let H := threeStepWeightEnergy lam w
  let D := sixNodeNodalPolynomial lam
  let D5 := Lagrange.nodal Finset.univ lam5
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) w z
  let q := sixNodeCubicDirectionalVariation
    (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w z
  let deltaK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) w z
  let deltaK1 := sixNodeMonicQuadraticDirectionalVariation
    (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)) w z
  let deltaU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) w z
  let deltaH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam v)) w) z
  let F := P * q + Q * p
  let R := Polynomial.C deltaH * K +
    Polynomial.C H * (deltaK1 - deltaK)
  have hdetFace : (finiteMomentGram 3 lam5 w5).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact hdet
  have hPface : P = threeStepWeightPolynomial lam5 w5 := by
    simpa [P, lam5, w5, threeStepWeightPolynomial_eq_sixNodeCanonicalCubic]
      using threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
        (lam := lam) (w := w) hzero
  have hpface : p = threeStepWeightPolynomialVariation lam5 w5 z5 := by
    simpa [p, z5,
      threeStepWeightPolynomialVariation_eq_sixNodeCubicDirectionalVariation]
      using threeStepWeightPolynomialVariation_sixNode_eq_face
        hzero hzzero hdet
  have hfactorFixed :=
    sixNode_fixedSheet_factor_directional_identity_of_regular
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  have hfactorJet : K * (p * Q + P * q) =
      D * deltaU + R := by
    dsimp [K, P, Q, p, q, deltaK, deltaK1, deltaU, deltaH, D, H, R]
      at hfactorFixed ⊢
    linear_combination hfactorFixed
  have hKdeg : K.natDegree ≤ 2 := by
    rw [show K = (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma) by simpa [K] using hK]
    exact (sixNodeAffineSecondKind_isMonicOfDegree rho sigma).natDegree_eq.le
  have hdeltaKdeg : deltaK.natDegree ≤ 1 := by
    exact sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
  have hdeltaK1deg : deltaK1.natDegree ≤ 1 := by
    exact sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
  have hdeltaQuot : deltaU = (K * F) /ₘ D := by
    apply sixNode_returnedNormalVariation_eq_quotient_of_factorJet
      (hD := sixNodeNodalPolynomial_isMonicOfDegree lam)
      hKdeg hdeltaKdeg hdeltaK1deg
    simpa [F, R] using hfactorJet
  have hDface : D = (Polynomial.X - Polynomial.C sigma) * D5 := by
    simpa [D, D5, lam5, halpha] using
      sixNodeNodalPolynomial_eq_face_mul alpha lam
  have hKface : K = (Polynomial.X - Polynomial.C rho) *
      (Polynomial.X - Polynomial.C sigma) := by
    simpa [K] using hK
  have hcancel : (K * F) /ₘ D =
      ((Polynomial.X - Polynomial.C rho) * F) /ₘ D5 := by
    rw [hKface, hDface]
    have hreorder :
        ((Polynomial.X - Polynomial.C rho) *
            (Polynomial.X - Polynomial.C sigma)) * F =
          (Polynomial.X - Polynomial.C sigma) *
            ((Polynomial.X - Polynomial.C rho) * F) := by ring
    rw [hreorder]
    exact mul_divByMonic_mul_cancel
      (Polynomial.monic_X_sub_C sigma) Lagrange.nodal_monic
  have hproduct (i : Fin 5) :
      P.eval (lam5 i) * Q.eval (lam5 i) = H := by
    simpa [P, Q, H, lam5] using
      sixNode_product_at_nodes_of_fixedSheet hfixed (alpha.succAbove i)
  have hPne (i : Fin 5) : P.eval (lam5 i) ≠ 0 := by
    intro hp
    have hi := hproduct i
    rw [hp, zero_mul] at hi
    exact henergy (by simpa [H] using hi.symm)
  have hQdeg : Q.natDegree ≤ 3 :=
    (sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam w)).natDegree_eq.le
  have hqdeg : q.natDegree ≤ 2 :=
    sixNodeCubicDirectionalVariation_natDegree_le_two _ _ _
  have hRdeg : R.natDegree ≤ 2 := by
    have hfirst : (Polynomial.C deltaH * K).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le deltaH K).trans hKdeg
    have hdiff : (deltaK1 - deltaK).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hdeltaK1deg hdeltaKdeg)
    have hsecond : (Polynomial.C H * (deltaK1 - deltaK)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le H _).trans hdiff
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le hfirst (hsecond.trans (by omega)))
  have hRalpha : R.eval (lam alpha) = 0 := by
    have hn := congrArg (fun G : Polynomial ℝ ↦ G.eval (lam alpha)) hfactorJet
    have hKalpha : K.eval (lam alpha) = 0 := by
      rw [hKface, halpha]
      simp
    simpa [Polynomial.eval_mul, Polynomial.eval_add,
      D, hKalpha] using hn.symm
  have hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5, fiveNodeNodalWeight lam5 i * (lam5 i - rho) *
        F.eval (lam5 i) * lam5 i ^ (j : ℕ) = 0 := by
    intro j
    let S : ℝ[X] := R * Polynomial.X ^ (j : ℕ)
    have hSdeg : S.natDegree ≤ 4 := by
      calc
        S.natDegree ≤ R.natDegree + (Polynomial.X ^ (j : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 + (j : ℕ) := by
          gcongr
          simp
        _ ≤ 4 := by omega
    have hsum6 := sixNode_nodalWeight_eval_sum_zero_of_natDegree_le_four
      hlam hSdeg
    have hterm (i : Fin 5) :
        fiveNodeNodalWeight lam5 i * (lam5 i - rho) *
            F.eval (lam5 i) * lam5 i ^ (j : ℕ) =
          sixNodeNodalWeight lam (alpha.succAbove i) *
            R.eval (lam5 i) * lam5 i ^ (j : ℕ) := by
      have hc := fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight
        hlam alpha i
      have hn := congrArg (fun G : Polynomial ℝ ↦ G.eval (lam5 i)) hfactorJet
      have hDnode : D.eval (lam5 i) = 0 := by
        exact sixNodeNodalPolynomial_eval_node lam (alpha.succAbove i)
      have hnode : K.eval (lam5 i) * F.eval (lam5 i) = R.eval (lam5 i) := by
        simpa [F, Polynomial.eval_mul, Polynomial.eval_add, hDnode,
          mul_comm, add_comm]
          using hn
      rw [hc, ← hnode, hKface]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, lam5,
        sixNodeFaceSpectrum_apply, halpha]
      ring
    have hsplit :
        ∑ i : Fin 6, sixNodeNodalWeight lam i * R.eval (lam i) *
            lam i ^ (j : ℕ) =
          ∑ i : Fin 5, sixNodeNodalWeight lam (alpha.succAbove i) *
            R.eval (lam5 i) * lam5 i ^ (j : ℕ) := by
      apply sum_fin_six_eq_face_of_eq_zero alpha
      rw [hRalpha]
      ring
    calc
      _ = ∑ i : Fin 5, sixNodeNodalWeight lam (alpha.succAbove i) *
            R.eval (lam5 i) * lam5 i ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hterm i
      _ = ∑ i : Fin 6, sixNodeNodalWeight lam i * R.eval (lam i) *
            lam i ^ (j : ℕ) := hsplit.symm
      _ = ∑ i : Fin 6, sixNodeNodalWeight lam i * S.eval (lam i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [S, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X]
          ring
      _ = 0 := hsum6
  have hsumQ : ∑ i : Fin 5,
      fiveNodeNodalWeight lam5 i * Q.eval (lam5 i) = 0 := by
    have hQnat : Q.natDegree < 5 :=
      lt_of_le_of_lt hQdeg (by norm_num)
    have hQdegree : Q.degree < (5 : WithBot ℕ) := by
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr hQnat)
    have hlag := lagrange_five_coeff_four
      (sixNodeFaceSpectrum_injective hlam alpha) hQdegree
    have hcoeff : Q.coeff 4 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hQdeg (by norm_num))
    rw [hcoeff] at hlag
    simpa [lam5, fiveNodeNodalWeight, mul_comm] using hlag
  have hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam5 i /
      (threeStepWeightPolynomial lam5 w5).eval (lam5 i) = 0 := by
    rw [← hPface]
    calc
      ∑ i : Fin 5, fiveNodeNodalWeight lam5 i / P.eval (lam5 i) =
          (1 / H) * ∑ i : Fin 5,
            fiveNodeNodalWeight lam5 i * Q.eval (lam5 i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply (div_eq_iff (hPne i)).2
        have hH : H ≠ 0 := by simpa [H] using henergy
        field_simp [hH]
        rw [← hproduct i]
        ring
      _ = 0 := by rw [hsumQ, mul_zero]
  have hPneFace : ∀ i : Fin 5,
      (threeStepWeightPolynomial lam5 w5).eval (lam5 i) ≠ 0 := by
    intro i
    rw [← hPface]
    exact hPne i
  have hnormal := fderiv_fiveNodeCanonicalRegularNormal_apply_of_sum_eq_zero
    hdetFace hPneFace hsum (z := z5)
  have hquot :=
    fiveNode_returnedNormalCoefficient_eq_regularizedQuotientResponse
    (P := P) (Q := Q) (p := p) (q := q)
    (sixNodeFaceSpectrum_injective hlam alpha) henergy
    hQdeg hqdeg hproduct hmoment
  rw [← hcancel, ← hdeltaQuot] at hquot
  rw [hnormal]
  rw [← hpface]
  simpa [lam5, w5, z5, H, D5, deltaU, Q,
    threeStepWeightPolynomial_eval, ← hPface,
    ← threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    using hquot

/-- Upper-pivot fixed-endpoint incidence.  It is the same identity after
interchanging the two displayed roots; the deleted node is now `rho`. -/
theorem fderiv_fiveNodeCanonicalRegularNormal_face_eq_upperFactorNormal_regularized
    {lam w z : Fin 6 → ℝ} {alpha : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (halpha : lam alpha = rho)
    (hzero : w alpha = 0) (hzzero : z alpha = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma)) :
    (fderiv ℝ
        (fiveNodeCanonicalRegularNormal (sixNodeFaceSpectrum alpha lam))
        (sixNodeFaceRestriction alpha w))
          (sixNodeFaceRestriction alpha z) =
      (-(sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval sigma /
          threeStepWeightEnergy lam w) *
        (sixNodeAffinePolynomialDirectionalVariation
          (sixNodeExplicitFactorNormal lam) w z).eval sigma := by
  have hKswap : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C sigma) *
        (Polynomial.X - Polynomial.C rho) := by
    rw [hK]
    ring
  exact fderiv_fiveNodeCanonicalRegularNormal_face_eq_lowerFactorNormal_regularized
    hlam halpha hzero hzzero hdet henergy hdetNext henergyNext
      hfixed hKswap

end

end ProofProject
