module

public import ProofProject.SixNodeActualReturnShear
public import ProofProject.SixNodeQuadraticRoots

@[expose] public section


/-!
# Rootwise form of the actual two-block quadratic shear

The polynomial shear is most useful in boundary charts through the
following coordinate-free consequence.  At a positive fixed-sheet point,
an arbitrary weight tangent whose incoming affine-normal variation vanishes
at one current root has zero first variation of the corresponding
current-to-return root increment.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- For a locally affine polynomial family which vanishes at the base, the
first derivative of evaluation along a moving endpoint is the same as at
the fixed base endpoint.  The endpoint-motion term is killed by the zero
base polynomial. -/
theorem hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
    {F : (Fin 6 → ℝ) → Polynomial ℝ}
    {W : ℝ → Fin 6 → ℝ} {r : ℝ → ℝ}
    {w z : Fin 6 → ℝ} {rho dr : ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (hr : HasDerivAt r dr 0) (hrzero : r 0 = rho)
    (hFzero : F w = 0)
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (F (W s)).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) :
    HasDerivAt (fun s ↦ (F (W s)).eval (r s))
      ((sixNodeAffinePolynomialDirectionalVariation F w z).eval rho) 0 := by
  have hc (j : Fin 2) : HasDerivAt
      (fun s ↦ (F (W s)).coeff (j : ℕ))
      ((fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z) 0 :=
    (hdiff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hW hWzero.symm
  have hc1zero : (F (W 0)).coeff 1 = 0 := by rw [hWzero, hFzero]; simp
  have hexplicit : HasDerivAt
      (fun s ↦ (F (W s)).coeff 1 * r s + (F (W s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * rho +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 := by
    have hraw : HasDerivAt
        (fun s : ℝ ↦ (F (W s)).coeff 1 * r s + (F (W s)).coeff 0)
        (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * r 0 +
          (F (W 0)).coeff 1 * dr +
          ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 :=
      ((hc (1 : Fin 2)).mul hr).add (hc (0 : Fin 2))
    rw [hrzero, hc1zero, zero_mul, add_zero] at hraw
    exact hraw
  have heq : (fun s ↦ (F (W s)).eval (r s)) =ᶠ[nhds 0]
      (fun s ↦ (F (W s)).coeff 1 * r s + (F (W s)).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs (r s)
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeAffinePolynomialDirectionalVariation]

/-- Both labelled current-to-return root increments are differentiable at a
positive separated fixed-sheet point. -/
theorem differentiableAt_sixNodeWeightRootIncrements_of_positive_fixedSheet
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦
          sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam v)) -
            sixNodeLowerRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w ∧
      DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦
          sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam
                (threeStepWeightReturn lam v)) -
            sixNodeUpperRootOfCoefficients
              (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hwNext : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hHNextPos :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hwNext
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hwNext)
      hHNextPos.ne').differentiableAt (by simp)
  have hcoeff : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hcoeffReturn : DifferentiableAt ℝ
      (fun v ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) w := by
    have houter : DifferentiableAt ℝ
        (sixNodeExplicitRecoveredQuadraticCoefficients lam)
        (threeStepWeightReturn lam w) := by rw [hreturn]; exact hcoeff
    exact houter.comp w hreturnDiff
  have hb0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
      rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hb1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
      -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
          (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlower : DifferentiableAt ℝ sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
      (by simp)
  have hupper : DifferentiableAt ℝ sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
      (by simp)
  have hlowerCurrent := hlower.comp w hcoeff
  have hupperCurrent := hupper.comp w hcoeff
  have hlowerReturn : DifferentiableAt ℝ
      (fun v ↦ sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v))) w := by
    have houter : DifferentiableAt ℝ sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by rw [hreturn]; exact hlower
    exact houter.comp w hcoeffReturn
  have hupperReturn : DifferentiableAt ℝ
      (fun v ↦ sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam v))) w := by
    have houter : DifferentiableAt ℝ sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by rw [hreturn]; exact hupper
    exact houter.comp w hcoeffReturn
  exact ⟨hlowerReturn.sub hlowerCurrent, hupperReturn.sub hupperCurrent⟩

/-- If the incoming affine-normal first variation vanishes at the lower
current root, then the lower current-to-return root increment has zero
directional derivative. -/
theorem fderiv_sixNodeWeightLowerRootIncrement_apply_eq_zero_of_normal_eval
    {lam w z : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hu : (sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z).eval rho = 0) :
    (fderiv ℝ
      (fun v : Fin 6 → ℝ ↦
        sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam v)) -
          sixNodeLowerRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w) z = 0 := by
  let line := sixNodeAffineWeightLine w z
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let KR : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ KF (threeStepWeightReturn lam v)
  let cF : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KF (line s)).coeff (j : ℕ)
  let cR : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KR (line s)).coeff (j : ℕ)
  let dcF : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z
  let dcR : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hwNext : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hHNextPos :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hwNext
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hwNext)
      hHNextPos.ne').differentiableAt (by simp)
  have hKFDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) w := by
    exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hKRDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KR v).coeff (j : ℕ)) w := by
    change DifferentiableAt ℝ
      ((fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) ∘
        threeStepWeightReturn lam) w
    have houter : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ))
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hKFDiff j
    exact houter.comp w hreturnDiff
  have hcF : HasDerivAt cF dcF 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKFDiff j)
  have hcR : HasDerivAt cR dcR 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKRDiff j)
  have hcF0 : cF 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cF, KF, line, sixNodeAffineWeightLine,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hcR0 : cR 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cR, KR, KF, line, hreturn,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hk0F : cF 0 0 = rho * sigma := by
    rw [hcF0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1F : cF 0 1 = -(rho + sigma) := by
    rw [hcF0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hk0R : cR 0 0 = rho * sigma := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1R : cR 0 1 = -(rho + sigma) := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hrootF := ProofProject.HasDerivAt.sixNodeLowerRootOfCoefficients
    hcF hk0F hk1F hrs
  have hrootR := ProofProject.HasDerivAt.sixNodeLowerRootOfCoefficients
    hcR hk0R hk1R hrs
  have hKrho : (sixNodeExplicitRecoveredQuadratic lam w).eval rho = 0 := by
    rw [hK]
    simp
  have hshear := sixNode_quadraticVariation_tangentTwoStep_shear
    (lam := lam) (w := w) (z := z) hlam hw hfixed
  have hshearEval := congrArg (fun P : Polynomial ℝ ↦ P.eval rho) hshear
  rw [Polynomial.eval_sub, Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root hKrho,
    Polynomial.eval_mul, hu, mul_zero, mul_zero] at hshearEval
  have hjet :
      (dcR 1 * rho + dcR 0) - (dcF 1 * rho + dcF 0) = 0 := by
    simpa [dcR, dcF, KR, KF,
      sixNodeMonicQuadraticDirectionalVariation] using hshearEval
  have hlineZero : HasDerivAt
      (fun s ↦ sixNodeLowerRootOfCoefficients (cR s) -
        sixNodeLowerRootOfCoefficients (cF s)) 0 0 := by
    have hsub : HasDerivAt
        (fun s : ℝ ↦ sixNodeLowerRootOfCoefficients (cR s) -
          sixNodeLowerRootOfCoefficients (cF s))
        ((dcR 1 * rho + dcR 0) / (sigma - rho) -
          (dcF 1 * rho + dcF 0) / (sigma - rho)) 0 :=
      hrootR.sub hrootF
    have hderivZero :
        (dcR 1 * rho + dcR 0) / (sigma - rho) -
          (dcF 1 * rho + dcF 0) / (sigma - rho) = 0 := by
      rw [← sub_div, hjet, zero_div]
    rw [hderivZero] at hsub
    exact hsub
  let rootF : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  let rootR : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v))
  have hcoeffF : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [differentiableAt_pi]
    exact hKFDiff
  have hcoeffR : DifferentiableAt ℝ
      (fun v ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) w := by
    rw [differentiableAt_pi]
    exact hKRDiff
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    have hb0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
        rho * sigma := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    have hb1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
        -(rho + sigma) := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    have heq : sixNodeQuadraticDiscriminant
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
          (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hrootOuter : DifferentiableAt ℝ
      sixNodeLowerRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
      (by simp)
  have hrootFDiff : DifferentiableAt ℝ rootF w := by
    exact hrootOuter.comp w hcoeffF
  have hrootRDiff : DifferentiableAt ℝ rootR w := by
    have houter : DifferentiableAt ℝ
        sixNodeLowerRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by
      rw [hreturn]
      exact hrootOuter
    exact houter.comp w hcoeffR
  let delta : (Fin 6 → ℝ) → ℝ := fun v ↦ rootR v - rootF v
  have hdeltaDiff : DifferentiableAt ℝ delta w :=
    hrootRDiff.sub hrootFDiff
  have hlineActual : HasDerivAt (fun s ↦ delta (line s))
      ((fderiv ℝ delta w) z) 0 :=
    ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      hdeltaDiff
  have heqLine : (fun s ↦ delta (line s)) =
      (fun s ↦ sixNodeLowerRootOfCoefficients (cR s) -
        sixNodeLowerRootOfCoefficients (cF s)) := by
    rfl
  have hzero : (fderiv ℝ delta w) z = 0 := by
    apply hlineActual.unique
    rw [heqLine]
    exact hlineZero
  exact hzero

/-- Reflected upper-root version of the preceding rootwise shear lemma. -/
theorem fderiv_sixNodeWeightUpperRootIncrement_apply_eq_zero_of_normal_eval
    {lam w z : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hu : (sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z).eval sigma = 0) :
    (fderiv ℝ
      (fun v : Fin 6 → ℝ ↦
        sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam
              (threeStepWeightReturn lam v)) -
          sixNodeUpperRootOfCoefficients
            (sixNodeExplicitRecoveredQuadraticCoefficients lam v)) w) z = 0 := by
  -- The proof is the same calculation at the other simple root.
  let line := sixNodeAffineWeightLine w z
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let KR : (Fin 6 → ℝ) → Polynomial ℝ :=
    fun v ↦ KF (threeStepWeightReturn lam v)
  let cF : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KF (line s)).coeff (j : ℕ)
  let cR : ℝ → (Fin 2 → ℝ) :=
    fun s j ↦ (KR (line s)).coeff (j : ℕ)
  let dcF : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z
  let dcR : Fin 2 → ℝ := fun j ↦
    (fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hwNext : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hHNextPos :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hwNext
  have hreturn : threeStepWeightReturn lam w = w :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hreturnDiff : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hwNext)
      hHNextPos.ne').differentiableAt (by simp)
  have hKFDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hw j).differentiableAt (by simp)
  have hKRDiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (KR v).coeff (j : ℕ)) w := by
    change DifferentiableAt ℝ
      ((fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ)) ∘
        threeStepWeightReturn lam) w
    have houter : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦ (KF v).coeff (j : ℕ))
        (threeStepWeightReturn lam w) := by rw [hreturn]; exact hKFDiff j
    exact houter.comp w hreturnDiff
  have hcF : HasDerivAt cF dcF 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKFDiff j)
  have hcR : HasDerivAt cR dcR 0 := by
    rw [hasDerivAt_pi]
    intro j
    exact ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (hKRDiff j)
  have hcF0 : cF 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cF, KF, line, sixNodeAffineWeightLine,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hcR0 : cR 0 = sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    ext j
    simp [cR, KR, KF, line, hreturn,
      sixNodeExplicitRecoveredQuadraticCoefficients]
  have hk0F : cF 0 0 = rho * sigma := by
    rw [hcF0]; change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]; exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1F : cF 0 1 = -(rho + sigma) := by
    rw [hcF0]; change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]; exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hk0R : cR 0 0 = rho * sigma := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1R : cR 0 1 = -(rho + sigma) := by
    rw [hcR0]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hrootF := ProofProject.HasDerivAt.sixNodeUpperRootOfCoefficients
    hcF hk0F hk1F hrs
  have hrootR := ProofProject.HasDerivAt.sixNodeUpperRootOfCoefficients
    hcR hk0R hk1R hrs
  have hKsigma : (sixNodeExplicitRecoveredQuadratic lam w).eval sigma = 0 := by
    rw [hK]; simp
  have hshear := sixNode_quadraticVariation_tangentTwoStep_shear
    (lam := lam) (w := w) (z := z) hlam hw hfixed
  have hshearEval := congrArg (fun P : Polynomial ℝ ↦ P.eval sigma) hshear
  rw [Polynomial.eval_sub, Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root hKsigma,
    Polynomial.eval_mul, hu, mul_zero, mul_zero] at hshearEval
  have hjet :
      (dcR 1 * sigma + dcR 0) - (dcF 1 * sigma + dcF 0) = 0 := by
    simpa [dcR, dcF, KR, KF,
      sixNodeMonicQuadraticDirectionalVariation] using hshearEval
  have hlineZero : HasDerivAt
      (fun s ↦ sixNodeUpperRootOfCoefficients (cR s) -
        sixNodeUpperRootOfCoefficients (cF s)) 0 0 := by
    have hsub : HasDerivAt
        (fun s : ℝ ↦ sixNodeUpperRootOfCoefficients (cR s) -
          sixNodeUpperRootOfCoefficients (cF s))
        ((dcR 1 * sigma + dcR 0) / (rho - sigma) -
          (dcF 1 * sigma + dcF 0) / (rho - sigma)) 0 :=
      hrootR.sub hrootF
    have hderivZero :
        (dcR 1 * sigma + dcR 0) / (rho - sigma) -
          (dcF 1 * sigma + dcF 0) / (rho - sigma) = 0 := by
      rw [← sub_div, hjet, zero_div]
    rw [hderivZero] at hsub
    exact hsub
  let rootF : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam v)
  let rootR : (Fin 6 → ℝ) → ℝ := fun v ↦
    sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v))
  have hcoeffF : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w := by
    rw [differentiableAt_pi]; exact hKFDiff
  have hcoeffR : DifferentiableAt ℝ
      (fun v ↦ sixNodeExplicitRecoveredQuadraticCoefficients lam
        (threeStepWeightReturn lam v)) w := by
    rw [differentiableAt_pi]; exact hKRDiff
  have hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0 := by
    have hb0 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 0 =
        rho * sigma := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
    have hb1 : sixNodeExplicitRecoveredQuadraticCoefficients lam w 1 =
        -(rho + sigma) := by
      change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
      rw [hK]
      exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
    have heq : sixNodeQuadraticDiscriminant
        (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
          (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hb0, hb1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hrootOuter : DifferentiableAt ℝ
      sixNodeUpperRootOfCoefficients
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) :=
    (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
      (by simp)
  have hrootFDiff : DifferentiableAt ℝ rootF w := hrootOuter.comp w hcoeffF
  have hrootRDiff : DifferentiableAt ℝ rootR w := by
    have houter : DifferentiableAt ℝ sixNodeUpperRootOfCoefficients
        (sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w)) := by rw [hreturn]; exact hrootOuter
    exact houter.comp w hcoeffR
  let delta : (Fin 6 → ℝ) → ℝ := fun v ↦ rootR v - rootF v
  have hdeltaDiff : DifferentiableAt ℝ delta w := hrootRDiff.sub hrootFDiff
  have hlineActual : HasDerivAt (fun s ↦ delta (line s))
      ((fderiv ℝ delta w) z) 0 :=
    ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      hdeltaDiff
  have heqLine : (fun s ↦ delta (line s)) =
      (fun s ↦ sixNodeUpperRootOfCoefficients (cR s) -
        sixNodeUpperRootOfCoefficients (cF s)) := by rfl
  have hzero : (fderiv ℝ delta w) z = 0 := by
    apply hlineActual.unique
    rw [heqLine]
    exact hlineZero
  exact hzero

end

end ProofProject
