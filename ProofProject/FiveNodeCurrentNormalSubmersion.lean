module

public import ProofProject.FiveNodeCompletionTransverseUnforced
public import ProofProject.SubmersionSquareDivision

@[expose] public section


/-!
# The five-node current normal on the probability hyperplane

This file supplies the scale direction needed to turn noncriticality of the
continued current normal into a normalized probability-tangent direction.
The result assumes that the conormal is nonzero: at a fully
self-dual fixed pair that assertion can fail.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 3000000

/-! ## Realizing arbitrary lower-cubic coefficient variations -/

/-- Dividing an arbitrary quadratic-bounded target variation by the
nonvanishing canonical cubic produces a weight direction whose canonical
cubic variation is exactly the target. -/
theorem threeStepWeightPolynomialVariation_eq_of_div_direction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w : ι → ℝ} {R : ℝ[X]}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hR : R.natDegree ≤ 2)
    (heval : ∀ i, (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0) :
    threeStepWeightPolynomialVariation lam w
        (fun i ↦ -w i * R.eval (lam i) /
          (threeStepWeightPolynomial lam w).eval (lam i)) = R := by
  let P := threeStepWeightPolynomial lam w
  let z : ι → ℝ := fun i ↦ -w i * R.eval (lam i) / P.eval (lam i)
  let S := threeStepWeightPolynomialVariation lam w z
  have hS : S.natDegree ≤ 2 := by
    exact threeStepWeightPolynomialVariation_natDegree_le_two lam w z
  have hmom (j : Fin 3) :
      finitePolynomialMoment lam w (S - R) (j : ℕ) = 0 := by
    have hvariation :=
      threeStepWeightPolynomialVariation_orthogonality
        (lam := lam) (w := w) (z := z) hdet j
    have hz : -(∑ i, z i * P.eval (lam i) * lam i ^ (j : ℕ)) =
        ∑ i, w i * R.eval (lam i) * lam i ^ (j : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [z]
      have hPi : P.eval (lam i) ≠ 0 := by
        simpa only [P] using heval i
      rw [div_mul_cancel₀ _ hPi]
      ring
    unfold finitePolynomialMoment
    calc
      (∑ i, w i * (S - R).eval (lam i) * lam i ^ (j : ℕ)) =
          ∑ i, (w i * S.eval (lam i) * lam i ^ (j : ℕ) -
            w i * R.eval (lam i) * lam i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Polynomial.eval_sub]
        ring
      _ = (∑ i, w i * S.eval (lam i) * lam i ^ (j : ℕ)) -
          (∑ i, w i * R.eval (lam i) * lam i ^ (j : ℕ)) := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by
        rw [hvariation, hz]
        ring
  have hdiff : (S - R).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le S R).trans (max_le hS hR)
  have hzero := polynomial_eq_zero_of_natDegree_le_two_of_moments
    hdet hdiff hmom
  exact sub_eq_zero.mp hzero

/-- If the full first derivative of the canonical five-node regular normal
vanishes at a positive fixed pair, then the two canonical cubics coincide.
Thus full self-duality is the only critical stratum for this scalar normal. -/
theorem fiveNodeCanonicalRegularNormal_fderiv_eq_zero_imp_cubics_eq
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w))
    (hcritical : fderiv ℝ (fiveNodeCanonicalRegularNormal mu) w = 0) :
    threeStepWeightPolynomial mu w =
      threeStepWeightPolynomial mu (threeStepWeightMap mu w) := by
  let P := threeStepWeightPolynomial mu w
  let v := threeStepWeightMap mu w
  let Q := threeStepWeightPolynomial mu v
  let H := threeStepWeightEnergy mu w
  let d : Fin 5 → ℝ := fiveNodeNodalWeight mu
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) = P.eval (mu i) by
      rfl, hi, zero_mul] at hnode
    exact hH.ne' (by simpa [H] using hnode.symm)
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hcurrent :
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w = 0 := by
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
      fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hmoment : fiveNodeMomentNormal mu w (fiveNodePivot mu w) = 0 :=
    (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
      hmu alpha hw (by simpa [P] using heval)).1 hcurrent
  have hcanonical : fiveNodeCanonicalRegularNormal mu w = 0 := by
    rw [fiveNodeCanonicalRegularNormal_eq_momentNormal
      hmu hw (by simpa [P] using heval)]
    exact hmoment
  have hreciprocal : ∑ i : Fin 5, d i / P.eval (mu i) = 0 := by
    rw [fiveNodeCanonicalRegularNormal_eq] at hcanonical
    change H * (∑ i : Fin 5, d i / P.eval (mu i)) = 0 at hcanonical
    exact (mul_eq_zero.mp hcanonical).resolve_left hH.ne'
  let aVector : Fin 5 → ℝ := fun i ↦ d i / P.eval (mu i) ^ 2
  have haMom (j : Fin 3) :
      ∑ i : Fin 5, aVector i * mu i ^ (j : ℕ) = 0 := by
    let R : ℝ[X] := X ^ (j : ℕ)
    let z : Fin 5 → ℝ := fun i ↦
      -w i * R.eval (mu i) / P.eval (mu i)
    have hR : R.natDegree ≤ 2 := by
      dsimp only [R]
      rw [Polynomial.natDegree_X_pow]
      omega
    have hvariation :
        threeStepWeightPolynomialVariation mu w z = R := by
      simpa only [z, P] using
        threeStepWeightPolynomialVariation_eq_of_div_direction
          hdet hR heval
    have hformula :=
      fderiv_fiveNodeCanonicalRegularNormal_apply_of_sum_eq_zero
        hdet (by simpa [P] using heval)
        (by simpa [d, P] using hreciprocal) (z := z)
    rw [hcritical] at hformula
    simp only [ContinuousLinearMap.zero_apply] at hformula
    rw [hvariation] at hformula
    have hsum : ∑ i : Fin 5,
        d i * R.eval (mu i) / P.eval (mu i) ^ 2 = 0 := by
      change 0 = -H * (∑ i : Fin 5,
        d i * R.eval (mu i) / P.eval (mu i) ^ 2) at hformula
      have hnegH : -H ≠ 0 := neg_ne_zero.mpr hH.ne'
      exact (mul_eq_zero.mp hformula.symm).resolve_left hnegH
    change ∑ i : Fin 5,
      (d i / P.eval (mu i) ^ 2) * mu i ^ (j : ℕ) = 0
    calc
      (∑ i : Fin 5,
          (d i / P.eval (mu i) ^ 2) * mu i ^ (j : ℕ)) =
          ∑ i : Fin 5,
            d i * R.eval (mu i) / P.eval (mu i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [R, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      _ = 0 := hsum
  obtain ⟨b, hb⟩ := five_point_annihilator_affine hmu haMom
  let a : ℝ := ∑ i : Fin 5, aVector i * mu i ^ 3
  have haffine (i : Fin 5) :
      (P.eval (mu i) ^ 2)⁻¹ = a * mu i + b := by
    have hi := hb i
    change d i / P.eval (mu i) ^ 2 =
      d i * (a * mu i + b) at hi
    rw [div_eq_mul_inv] at hi
    exact mul_left_cancel₀ (fiveNode_nodalWeight_ne_zero hmu i) hi
  have hprod (i : Fin 5) : P.eval (mu i) * Q.eval (mu i) = H := by
    have hnode := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    simpa [P, Q, v, H] using hnode
  let L : ℝ[X] := C (H * a) * X + C (H * b - 1)
  have hevalIdentity (i : Fin 5) :
      (P * L).eval (mu i) = (Q - P).eval (mu i) := by
    have hPi : P.eval (mu i) ≠ 0 := heval i
    have hinv : (P.eval (mu i) ^ 2)⁻¹ = a * mu i + b :=
      haffine i
    have hQi : Q.eval (mu i) = H / P.eval (mu i) := by
      apply (mul_left_cancel₀ hPi)
      rw [hprod i]
      field_simp [hPi]
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, L]
    rw [hQi]
    calc
      P.eval (mu i) * (H * a * mu i + (H * b - 1)) =
          P.eval (mu i) * (H * (a * mu i + b) - 1) := by ring
      _ = P.eval (mu i) *
          (H * (P.eval (mu i) ^ 2)⁻¹ - 1) := by rw [hinv]
      _ = H / P.eval (mu i) - P.eval (mu i) := by
        field_simp [hPi]
  have hP : P.IsMonicOfDegree 3 := by
    simpa [P] using threeStepWeightPolynomial_isMonicOfDegree mu w
  have hQ : Q.IsMonicOfDegree 3 := by
    simpa [Q, v] using threeStepWeightPolynomial_isMonicOfDegree mu v
  have hLdegree : L.natDegree ≤ 1 := by
    dsimp only [L]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le
    · rw [Polynomial.natDegree_C]
      omega
  have hleftDegree : (P * L).natDegree < 5 := by
    calc
      (P * L).natDegree ≤ P.natDegree + L.natDegree :=
        Polynomial.natDegree_mul_le
      _ < 5 := by rw [hP.natDegree_eq]; omega
  have hrightDegree : (Q - P).natDegree < 5 := by
    exact (hQ.natDegree_sub_lt (by norm_num) hP).trans (by norm_num)
  have hidentity : P * L = Q - P :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq
      (P * L) (Q - P) hmu hevalIdentity (by
        simpa using max_lt hleftDegree hrightDegree)
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  have hP4 : P.coeff 4 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt (by omega))
  have hQ4 : Q.coeff 4 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt (by omega))
  have hcoeff4 : (P * L).coeff 4 = H * a := by
    dsimp only [L]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X,
      hP3, hP4]
  have ha : a = 0 := by
    have hc := congrArg (fun R : ℝ[X] ↦ R.coeff 4) hidentity
    rw [hcoeff4, Polynomial.coeff_sub, hQ4, hP4, sub_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left hH.ne'
  have hPzero (n : ℕ) (hn : 3 < n) : P.coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree_eq.trans_lt hn)
  have hQ3 : Q.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hcoeff3 : (P * L).coeff 3 = H * b - 1 := by
    dsimp only [L]
    rw [ha]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X,
      hP3, hPzero]
  have hbunit : H * b - 1 = 0 := by
    have hc := congrArg (fun R : ℝ[X] ↦ R.coeff 3) hidentity
    rw [hcoeff3, Polynomial.coeff_sub, hQ3, hP3, sub_self] at hc
    exact hc
  have hLzero : L = 0 := by
    dsimp only [L]
    rw [ha, mul_zero, hbunit]
    simp
  rw [hLzero, mul_zero] at hidentity
  exact (sub_eq_zero.mp hidentity.symm).symm

/-- Criticality of the collision-safe current-root normal also forces full
self-duality.  At a fixed pair the current normal is a nonzero smooth scalar
multiple of the canonical reciprocal-moment normal; the latter's critical
stratum was identified in the preceding theorem. -/
theorem fiveNodeContinuedCurrentNormal_fderiv_eq_zero_imp_cubics_eq
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (hw : ∀ i, 0 < w i)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w))
    (hcritical :
      fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w = 0) :
    threeStepWeightPolynomial mu w =
      threeStepWeightPolynomial mu (threeStepWeightMap mu w) := by
  let normal := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let canonical := fiveNodeCanonicalRegularNormal mu
  let theta := fiveNodeCurrentRecoveryPivot mu
  let curvature : (Fin 5 → ℝ) → ℝ := fun x ↦
    fiveNodeMomentCurvature mu x (theta x)
  let partnerEnergy : (Fin 5 → ℝ) → ℝ := fun x ↦
    threeStepWeightEnergy mu (threeStepWeightMap mu x)
  let D := Lagrange.nodal Finset.univ mu
  let nodalValue : (Fin 5 → ℝ) → ℝ := fun x ↦ D.eval (theta x)
  let scale : (Fin 5 → ℝ) → ℝ := fun x ↦
    partnerEnergy x / curvature x / nodalValue x
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) :
      threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i),
      hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  let v := threeStepWeightMap mu w
  have hv (i : Fin 5) : 0 < v i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hdetNext : (finiteMomentGram 3 mu v).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have htheta : theta w = fiveNodePivot mu w := by
    exact fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw
  have hgap (i : Fin 5) : mu i - theta w ≠ 0 := by
    intro hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [show mu i - fiveNodePivot mu w = mu i - theta w by rw [htheta],
      hzero] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hcurvaturePos : 0 < curvature w := by
    have hterm (i : Fin 5) : 0 < w i / (mu i - theta w) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (hgap i))
    dsimp only [curvature, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
        (Finset.mem_univ 0))
  have hDvalue : nodalValue w ≠ 0 := by
    dsimp only [nodalValue]
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap i)).symm
  have hscaleNe : scale w ≠ 0 := by
    dsimp only [scale, partnerEnergy]
    exact div_ne_zero (div_ne_zero hJ.ne' hcurvaturePos.ne') hDvalue
  have hthetaSmooth : ContDiffAt ℝ ⊤ theta w := by
    simpa only [theta] using
      contDiffAt_fiveNodeCurrentRecoveryPivot hmu hdet hH.ne'
  have hcurvatureSmooth : ContDiffAt ℝ ⊤ curvature w := by
    dsimp only [curvature, fiveNodeMomentCurvature]
    apply ContDiffAt.sum
    intro i _
    have hcoord : ContDiffAt ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x i) w :=
      contDiffAt_apply ℝ (fun _ ↦ ℝ) i w
    have hden : ContDiffAt ℝ ⊤ (fun x ↦ mu i - theta x) w :=
      contDiffAt_const.sub hthetaSmooth
    exact hcoord.div (hden.pow 2) (pow_ne_zero 2 (hgap i))
  have hmapSmooth : ContDiffAt ℝ ⊤ (threeStepWeightMap mu) w :=
    contDiffAt_threeStepWeightMap mu hdet hH.ne'
  have hpartnerEnergySmooth : ContDiffAt ℝ ⊤ partnerEnergy w := by
    have houter := contDiffAt_threeStepWeightEnergy mu hdetNext
    simpa only [partnerEnergy, v, Function.comp_def] using
      houter.comp w hmapSmooth
  have hnodalValueSmooth : ContDiffAt ℝ ⊤ nodalValue w := by
    have houter : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ D.eval t) (theta w) := by
      simpa [Polynomial.aeval_def] using
        (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) D ⊤).contDiffAt
    simpa only [nodalValue, Function.comp_def] using
      houter.comp w hthetaSmooth
  have hscaleSmooth : ContDiffAt ℝ ⊤ scale w := by
    dsimp only [scale]
    exact (hpartnerEnergySmooth.div hcurvatureSmooth hcurvaturePos.ne').div
      hnodalValueSmooth hDvalue
  have hnormalSmooth : ContDiffAt ℝ ⊤ normal w := by
    let missing := fiveNodeContinuedFactorNormalAtMissingRoot mu alpha
    let top : (Fin 5 → ℝ) → ℝ := fun x ↦
      (fiveNodeVirtualCubicProductDefect mu alpha x).coeff 5
    have hmissing : ContDiffAt ℝ ⊤ missing w := by
      simpa only [missing, v] using
        contDiffAt_fiveNodeContinuedFactorNormalAtMissingRoot
          hmu alpha hdet hH.ne' hdetNext
    have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap mu) w :=
      contDiffAt_threeStepWeightMap mu hdet hH.ne'
    have hP2 : ContDiffAt ℝ ⊤
        (fun x ↦ (threeStepWeightPolynomial mu x).coeff 2) w :=
      contDiffAt_threeStepWeightPolynomial_coeff mu hdet (2 : Fin 3)
    have hQ2 : ContDiffAt ℝ ⊤
        (fun x ↦ (threeStepWeightPolynomial mu
          (threeStepWeightMap mu x)).coeff 2) w := by
      exact (contDiffAt_threeStepWeightPolynomial_coeff
        mu hdetNext (2 : Fin 3)).comp w hmap
    have htop : ContDiffAt ℝ ⊤ top w := by
      have htopEq : top = fun x ↦
          (threeStepWeightPolynomial mu x).coeff 2 +
            (threeStepWeightPolynomial mu
              (threeStepWeightMap mu x)).coeff 2 -
                (fiveNodeCompletedNodalPolynomial mu alpha).coeff 5 := by
        funext x
        unfold top fiveNodeVirtualCubicProductDefect
        rw [Polynomial.coeff_sub,
          fiveNode_monicCubic_mul_monicCubic_coeff_five
            (threeStepWeightPolynomial_isMonicOfDegree mu x)
            (threeStepWeightPolynomial_isMonicOfDegree mu
              (threeStepWeightMap mu x))]
      rw [htopEq]
      exact (hP2.add hQ2).sub contDiffAt_const
    have heq : normal = fun x ↦ missing x +
        (fiveNodeCurrentRecoveryPivot mu x - alpha) * top x := by
      funext x
      unfold normal missing top
      unfold fiveNodeContinuedFactorNormalAtCurrentPivot
        fiveNodeContinuedFactorNormalAtMissingRoot
      ring
    rw [heq]
    exact hmissing.add
      ((hthetaSmooth.sub contDiffAt_const).mul htop)
  have hcanonicalSmooth : ContDiffAt ℝ ⊤ canonical w := by
    simpa only [canonical] using
      contDiffAt_fiveNodeCanonicalRegularNormal hdet
        (by simpa only [threeStepWeightPolynomial_eval] using heval)
  have hcurrentZero : normal w = 0 := by
    dsimp only [normal]
    unfold fiveNodeContinuedFactorNormalAtCurrentPivot
      fiveNodeVirtualCubicProductDefect
    rw [hfixed]
    simp
  have hcanonicalZero : canonical w = 0 := by
    dsimp only [canonical]
    rw [fiveNodeCanonicalRegularNormal_eq_momentNormal hmu hw
      (by simpa only [threeStepWeightPolynomial_eval] using heval)]
    exact
      (fiveNodeContinuedFactorNormalAtCurrentPivot_eq_zero_iff_momentNormal
        hmu alpha hw heval).1 (by simpa only [normal] using hcurrentZero)
  have hpositiveEventually : ∀ᶠ x in nhds w, ∀ i, 0 < x i := by
    exact Filter.eventually_all.mpr fun i ↦ by
      have hi : ContinuousAt (fun x : Fin 5 → ℝ ↦ x i) w :=
        (contDiffAt_apply ℝ (fun _ ↦ ℝ) (n := 1) i w).continuousAt
      exact hi.tendsto.eventually (eventually_gt_nhds (hw i))
  have hevalEventually : ∀ᶠ x in nhds w,
      ∀ i, threeStepWeightEval mu x (mu i) ≠ 0 := by
    exact Filter.eventually_all.mpr fun i ↦
      (contDiffAt_threeStepWeightEval mu hdet (mu i)).continuousAt.tendsto.eventually
        (eventually_ne_nhds (heval i))
  have hnormalEq : normal =ᶠ[nhds w] fun x ↦ scale x * canonical x := by
    filter_upwards [hpositiveEventually, hevalEventually] with x hxpos hxeval
    have hpivotX := fiveNodeCurrentRecoveryPivot_eq_pivot hmu hxpos
    have hnormalX :=
      fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
        hmu alpha hxpos hxeval
    have hcanonicalX :=
      fiveNodeCanonicalRegularNormal_eq_momentNormal hmu hxpos
        (by simpa only [threeStepWeightPolynomial_eval] using hxeval)
    dsimp only [normal, scale, partnerEnergy, curvature, nodalValue,
      canonical, theta, D]
    rw [hnormalX, hcanonicalX, hpivotX]
    unfold fiveNodePivotDisplacement
    ring
  have hprodDeriv :=
    hscaleSmooth.differentiableAt (by simp) |>.hasFDerivAt.mul
      (hcanonicalSmooth.differentiableAt (by simp) |>.hasFDerivAt)
  have hprodDeriv' : HasFDerivAt (scale * canonical)
      (scale w • fderiv ℝ canonical w) w := by
    simpa only [hcanonicalZero, zero_smul, add_zero] using hprodDeriv
  have hnormalDeriv : HasFDerivAt normal
      (scale w • fderiv ℝ canonical w) w :=
    hprodDeriv'.congr_of_eventuallyEq hnormalEq
  have hderivEq : fderiv ℝ normal w =
      scale w • fderiv ℝ canonical w := by
    exact (hnormalSmooth.differentiableAt (by simp) |>.hasFDerivAt).unique
      hnormalDeriv
  have hcanonicalCritical : fderiv ℝ canonical w = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ ↦ L z) hderivEq
    rw [hcritical] at hz
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hscaleNe
  exact fiveNodeCanonicalRegularNormal_fderiv_eq_zero_imp_cubics_eq
    hmu hw hfixed (by simpa only [canonical] using hcanonicalCritical)

/-- The collision-safe current-root normal is invariant under common
nonzero rescaling on the regular locus. -/
theorem fiveNodeContinuedFactorNormalAtCurrentPivot_const_mul
    {mu w : Fin 5 → ℝ} {alpha c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (hdetScaled :
      (finiteMomentGram 3 mu (fun i ↦ c * w i)).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0) :
    fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
        (fun i ↦ c * w i) =
      fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w := by
  have hP := threeStepWeightPolynomial_const_mul
    (lam := mu) (w := w) (c := c) hc hdet hdetScaled
  have hmap := threeStepWeightMap_const_mul
    (lam := mu) (w := w) (c := c) hc hdet hdetScaled henergy
  unfold fiveNodeContinuedFactorNormalAtCurrentPivot
    fiveNodeVirtualCubicProductDefect
  rw [hP, hmap]

/-- Smoothness of the collision-safe current normal.  Only the two
successive moment systems occur; no root separation or resultant occurs. -/
theorem contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot
    {mu w : Fin 5 → ℝ} (alpha : ℝ)
    (hdet : (finiteMomentGram 3 mu w).det ≠ 0)
    (henergy : threeStepWeightEnergy mu w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w := by
  let T : (Fin 5 → ℝ) → Fin 5 → ℝ := threeStepWeightMap mu
  let P : (Fin 5 → ℝ) → ℝ[X] := threeStepWeightPolynomial mu
  let Q : (Fin 5 → ℝ) → ℝ[X] := fun v ↦
    threeStepWeightPolynomial mu (T v)
  let D := fiveNodeCompletedNodalPolynomial mu alpha
  let explicit : (Fin 5 → ℝ) → ℝ := fun v ↦
    ((P v).coeff 1 + (P v).coeff 2 * (Q v).coeff 2 +
          (Q v).coeff 1 - D.coeff 4) +
      (-alpha - D.coeff 5) *
        ((P v).coeff 2 + (Q v).coeff 2 - D.coeff 5)
  have hT : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap mu hdet henergy
  have hP (j : Fin 3) : ContDiffAt ℝ ⊤
      (fun v ↦ (P v).coeff (j : ℕ)) w := by
    simpa [P] using contDiffAt_threeStepWeightPolynomial_coeff mu hdet j
  have hQ (j : Fin 3) : ContDiffAt ℝ ⊤
      (fun v ↦ (Q v).coeff (j : ℕ)) w := by
    have houter :=
      contDiffAt_threeStepWeightPolynomial_coeff mu hdetNext j
    simpa [Q, T, Function.comp_def] using houter.comp w hT
  have hexplicit : ContDiffAt ℝ ⊤ explicit w := by
    dsimp only [explicit]
    exact ((((hP (1 : Fin 3)).add
      ((hP (2 : Fin 3)).mul (hQ (2 : Fin 3)))).add
        (hQ (1 : Fin 3))).sub contDiffAt_const).add
      ((contDiffAt_const.sub contDiffAt_const).mul
        (((hP (2 : Fin 3)).add (hQ (2 : Fin 3))).sub
          contDiffAt_const))
  have heq : fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha =
      explicit := by
    funext v
    let Pv := P v
    let Qv := Q v
    have hPv : Pv.IsMonicOfDegree 3 := by
      simpa [Pv, P] using threeStepWeightPolynomial_isMonicOfDegree mu v
    have hQv : Qv.IsMonicOfDegree 3 := by
      simpa [Qv, Q, T] using
        threeStepWeightPolynomial_isMonicOfDegree mu (T v)
    dsimp only [fiveNodeContinuedFactorNormalAtCurrentPivot,
      fiveNodeVirtualCubicProductDefect]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
      monicCubic_mul_monicCubic_coeff_four hPv hQv,
      fiveNode_monicCubic_mul_monicCubic_coeff_five hPv hQv]
  rw [heq]
  exact hexplicit

/-- At a positive regular weight, the radial derivative of the current
normal vanishes.  This is the infinitesimal form of scale invariance. -/
theorem fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_radial_eq_zero
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0) :
    (fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) w =
      0 := by
  let normal := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * w i
  have hdet : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (i : Fin 5) : 0 < threeStepWeightMap mu w i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hdetNext :
      (finiteMomentGram 3 mu (threeStepWeightMap mu w)).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have hnormalDiff : DifferentiableAt ℝ normal w :=
    (contDiffAt_fiveNodeContinuedFactorNormalAtCurrentPivot
      alpha hdet hH.ne' hdetNext).differentiableAt (by simp)
  have hline : HasDerivAt line w 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)) using 1
    simp
  have hlineZero : line 0 = w := by
    funext i
    simp [line]
  have hchain : HasDerivAt (fun s ↦ normal (line s))
      ((fderiv ℝ normal w) w) 0 :=
    hnormalDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  have hpositive : ∀ᶠ s in nhds (0 : ℝ), 0 < 1 + s := by
    filter_upwards
      [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    linarith
  have heq : (fun s ↦ normal (line s)) =ᶠ[nhds 0]
      (fun _ ↦ normal w) := by
    filter_upwards [hpositive] with s hs
    have hwScaled (i : Fin 5) : 0 < (1 + s) * w i :=
      mul_pos hs (hw i)
    have hdetScaled :
        (finiteMomentGram 3 mu (fun i ↦ (1 + s) * w i)).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hwScaled
    rw [show line s = fun i ↦ (1 + s) * w i by
      funext i
      dsimp only [line]
      ring]
    exact fiveNodeContinuedFactorNormalAtCurrentPivot_const_mul
      hs.ne' hdet hdetScaled hH.ne'
  have hconst : HasDerivAt (fun _ : ℝ ↦ normal w) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) _
  exact (hchain.congr_of_eventuallyEq heq.symm).unique hconst

/-- A noncritical continued current normal admits a unit-normalized
probability-tangent direction. -/
theorem fiveNodeContinuedCurrentNormal_exists_probabilityDirection_fderiv_eq_one
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hnoncritical :
      fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w ≠ 0) :
    ∃ z : Fin 5 → ℝ,
      (∑ i, z i = 0) ∧
      (fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z =
        1 := by
  apply exists_probabilityTangent_apply_eq_one_of_ne_zero w
    (fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w)
    hsum
  · exact fderiv_fiveNodeContinuedFactorNormalAtCurrentPivot_radial_eq_zero
      hmu alpha hw heval
  · exact hnoncritical

/-- Away from the self-dual fixed-pair stratum, the collision-safe current
normal is automatically a submersion on the probability hyperplane. -/
theorem fiveNodeContinuedCurrentNormal_exists_probabilityDirection_of_cubics_ne
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1)
    (hfixed :
      threeStepWeightPolynomial mu w *
          threeStepWeightPolynomial mu (threeStepWeightMap mu w) =
        fiveNodeCompletedNodalPolynomial mu alpha +
          C (threeStepWeightEnergy mu w))
    (hnonselfdual : threeStepWeightPolynomial mu w ≠
      threeStepWeightPolynomial mu (threeStepWeightMap mu w)) :
    ∃ z : Fin 5 → ℝ,
      (∑ i, z i = 0) ∧
      (fderiv ℝ (fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha) w) z =
        1 := by
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have heval (i : Fin 5) : threeStepWeightEval mu w (mu i) ≠ 0 := by
    intro hi
    have hnode := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C] at hnode
    rw [show (fiveNodeCompletedNodalPolynomial mu alpha).eval (mu i) = 0 by
      rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
        Polynomial.eval_mul, Lagrange.eval_nodal_at_node
          (Finset.mem_univ i), zero_mul],
      zero_add] at hnode
    rw [show (threeStepWeightPolynomial mu w).eval (mu i) =
        threeStepWeightEval mu w (mu i) by
      exact threeStepWeightPolynomial_eval mu w (mu i),
      hi, zero_mul] at hnode
    exact hH.ne' hnode.symm
  apply fiveNodeContinuedCurrentNormal_exists_probabilityDirection_fderiv_eq_one
    hmu alpha hw hsum heval
  intro hcritical
  apply hnonselfdual
  exact fiveNodeContinuedCurrentNormal_fderiv_eq_zero_imp_cubics_eq
    hmu hw hfixed hcritical

end

end ProofProject
