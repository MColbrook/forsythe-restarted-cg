module

public import ProofProject.SixNodeSignedEndpointMovingNormalCornerFixed
public import ProofProject.SixNodeBoundarySingleNormalFixedReturn

@[expose] public section


/-!
# Deleted-support incidence in the moving-normal chart

On the upper-amplitude face, zero lower moving-root normal fixes the lower
two-block root.  The reflected statement fixes the upper root on the
lower-amplitude face.  These are the exact opposite-face germs required by
the nested Hadamard division.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- A separated monic quadratic is the product of its two quadratic-formula
roots. -/
theorem monicQuadratic_eq_factored_formula_roots
    {K : Polynomial ℝ} (hK : K.IsMonicOfDegree 2)
    (horder :
      sixNodeLowerRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i) <
        sixNodeUpperRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i)) :
    K =
      (Polynomial.X - Polynomial.C
        (sixNodeLowerRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i))) *
      (Polynomial.X - Polynomial.C
        (sixNodeUpperRootOfCoefficients (fun i : Fin 2 ↦ K.coeff i))) := by
  let k : Fin 2 → ℝ := fun i ↦ K.coeff i
  let rho := sixNodeLowerRootOfCoefficients k
  let sigma := sixNodeUpperRootOfCoefficients k
  have hsqrtPos : 0 < Real.sqrt (sixNodeQuadraticDiscriminant k) := by
    rw [← sixNodeUpperRoot_sub_lowerRoot]
    exact sub_pos.mpr horder
  have hdisc : 0 ≤ sixNodeQuadraticDiscriminant k :=
    (Real.sqrt_pos.1 hsqrtPos).le
  have hrho : K.eval rho = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hK]
    exact sixNodeLowerRootOfCoefficients_equation hdisc
  have hsigma : K.eval sigma = 0 := by
    rw [monicQuadratic_eval_eq_coefficients hK]
    exact sixNodeUpperRootOfCoefficients_equation hdisc
  simpa [k, rho, sigma] using
    (monicQuadratic_eq_of_returnedRootPair hK
      ⟨hrho, hsigma, ne_of_lt horder⟩)

/-- Paired deleted-support/primary-normal face incidence. -/
theorem eventually_sixNodeSignedEndpointMovingNormalRootIncrements_eq_zero_on_opposite_faces
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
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
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    ∀ᶠ t in nhds target₀,
      (t.1.2 = 0 → t.2.2 0 = 0 → deltaRho t = 0) ∧
      (t.1.1 = 0 → t.2.2 1 = 0 → deltaSigma t = 0) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  have hinv₀ : inv target₀ = 0 :=
    sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target₀ :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hmoving₀] using hmovingSmooth.continuousAt.tendsto
  have hlowerOuter := contDiffAt_sixNodeSignedEndpointTargetCurrentLowerRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hupperOuter := contDiffAt_sixNodeSignedEndpointTargetCurrentUpperRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower target₀ := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointTargetCurrentLowerRoot
          lam base gamma beta pivot inv) (movingInv target₀) := by
      rw [hmoving₀]
      exact hlowerOuter
    exact houter.comp target₀ hmovingSmooth
  have hupperSmooth : ContDiffAt ℝ ⊤ upper target₀ := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointTargetCurrentUpperRoot
          lam base gamma beta pivot inv) (movingInv target₀) := by
      rw [hmoving₀]
      exact hupperOuter
    exact houter.comp target₀ hmovingSmooth
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower₀ : lower target₀ = lam gamma := by
    have harg :
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rw [hmoving₀, hinv₀]
      rfl
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
      lam gamma
    rw [harg]
    exact sixNodeLowerRootOfCoefficients_eq
      hcoeffZero hcoeffOne horder
  have hupper₀ : upper target₀ = lam beta := by
    have harg :
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rw [hmoving₀, hinv₀]
      rfl
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot
        ((inv (movingInv target₀)).2, (inv (movingInv target₀)).1) =
      lam beta
    rw [harg]
    exact sixNodeUpperRootOfCoefficients_eq
      hcoeffZero hcoeffOne horder
  have hrootOrder : ∀ᶠ t in nhds target₀, lower t < upper t := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper target₀ - lower target₀ := by
      rw [hupper₀, hlower₀]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with t ht
    change 0 < upper t - lower t at ht
    linarith
  have hlowerBelowBeta : ∀ᶠ t in nhds target₀, lower t < lam beta := by
    have hbase : lower target₀ < lam beta := by rw [hlower₀]; exact horder
    exact hlowerSmooth.continuousAt (eventually_lt_nhds hbase)
  have hgammaBelowUpper : ∀ᶠ t in nhds target₀, lam gamma < upper t := by
    have hbase : lam gamma < upper target₀ := by rw [hupper₀]; exact horder
    exact hupperSmooth.continuousAt (eventually_gt_nhds hbase)
  have hregularRaw :=
    eventually_sixNodeSignedEndpointTargetWeight_regular_denominators
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hregular := hmovingT.eventually hregularRaw
  have hnormal :=
    eventually_sixNodeSignedEndpointMovingNormalInverse_currentFactorNormal_evals_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingAmp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvAmpRaw :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvAmp := hmovingT.eventually hinvAmpRaw
  filter_upwards [hrootOrder, hlowerBelowBeta, hgammaBelowUpper,
      hregular, hnormal, hmovingAmp, hinvAmp] with
      t hord hlb hgu hreg hnorm hmAmp hiAmp
  have hsourceAmp : (source t).1 = t.1 := by
    rw [show (source t).1 = (movingInv t).1 by exact hiAmp, hmAmp]
  constructor
  · intro hy hzRho
    let s := source t
    let w := sixNodeSignedEndpointWeight base gamma beta pivot (s.2, s.1)
    let K := sixNodeExplicitRecoveredQuadratic lam w
    have hwZero : w beta = 0 := by
      have hsy : s.1.2 = 0 := by
        rw [show s.1 = t.1 by exact hsourceAmp, hy]
      change sixNodeSignedEndpointWeight base gamma beta pivot
          (s.2, s.1) beta = 0
      rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
      simp [hsy]
    have hKmonic : K.IsMonicOfDegree 2 := by
      exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hreg.1 hreg.2.1
    have hKroots : K =
        (Polynomial.X - Polynomial.C (lower t)) *
          (Polynomial.X - Polynomial.C (upper t)) := by
      have hlowerDef : lower t =
          sixNodeLowerRootOfCoefficients
            (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by
        rfl
      have hupperDef : upper t =
          sixNodeUpperRootOfCoefficients
            (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by
        rfl
      rw [hlowerDef, hupperDef]
      exact monicQuadratic_eq_factored_formula_roots hKmonic hord
    have hbetaRoot : K.eval (lam beta) = 0 := by
      have hrec := sixNode_explicit_recovery_identity_of_regular
        (w := w) hlam hreg.1 hreg.2.1 beta
      rw [hwZero, zero_mul] at hrec
      have hcoeff : threeStepWeightEnergy lam w *
          sixNodeNodalWeight lam beta ≠ 0 :=
        mul_ne_zero hreg.2.1 (sixNode_nodalWeight_ne_zero hlam beta)
      exact (mul_eq_zero.mp
        (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hcoeff
    have hupperEq : upper t = lam beta := by
      have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam beta))
        hKroots
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at heval
      rw [hbetaRoot] at heval
      have hmul : (lam beta - lower t) * (lam beta - upper t) = 0 := by
        simpa using heval.symm
      have hleft : lam beta - lower t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlb)
      have hright : lam beta - upper t = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hleft
      linarith
    have hmass : ∑ i : Fin 6, w i = 1 :=
      sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (s.2, s.1)
    have hnormalRho :
        (sixNodeExplicitFactorNormal lam w).eval (lower t) = 0 := by
      simpa [w, lower, source,
        sixNodeSignedEndpointTargetCurrentFactorNormal,
        sixNodeSignedEndpointTargetWeight] using hnorm.1.trans hzRho
    have hreturn : threeStepWeightReturn lam w = w :=
      threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
        hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hwZero
        hupperEq.symm (by simpa [K, hupperEq] using hKroots) hnormalRho
    change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot (s.2, s.1) = 0
    simp [sixNodeSignedEndpointLowerRootIncrement,
      sixNodeSignedEndpointReturnedLowerRoot,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w, hreturn]
  · intro hx hzSigma
    let s := source t
    let w := sixNodeSignedEndpointWeight base gamma beta pivot (s.2, s.1)
    let K := sixNodeExplicitRecoveredQuadratic lam w
    have hwZero : w gamma = 0 := by
      have hsx : s.1.1 = 0 := by
        rw [show s.1 = t.1 by exact hsourceAmp, hx]
      change sixNodeSignedEndpointWeight base gamma beta pivot
          (s.2, s.1) gamma = 0
      rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
      simp [hsx]
    have hKmonic : K.IsMonicOfDegree 2 := by
      exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hreg.1 hreg.2.1
    have hKroots : K =
        (Polynomial.X - Polynomial.C (lower t)) *
          (Polynomial.X - Polynomial.C (upper t)) := by
      have hlowerDef : lower t =
          sixNodeLowerRootOfCoefficients
            (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by
        rfl
      have hupperDef : upper t =
          sixNodeUpperRootOfCoefficients
            (fun i : Fin 2 ↦ K.coeff (i : ℕ)) := by
        rfl
      rw [hlowerDef, hupperDef]
      exact monicQuadratic_eq_factored_formula_roots hKmonic hord
    have hgammaRoot : K.eval (lam gamma) = 0 := by
      have hrec := sixNode_explicit_recovery_identity_of_regular
        (w := w) hlam hreg.1 hreg.2.1 gamma
      rw [hwZero, zero_mul] at hrec
      have hcoeff : threeStepWeightEnergy lam w *
          sixNodeNodalWeight lam gamma ≠ 0 :=
        mul_ne_zero hreg.2.1 (sixNode_nodalWeight_ne_zero hlam gamma)
      exact (mul_eq_zero.mp
        (by simpa [K, mul_assoc] using hrec.symm)).resolve_left hcoeff
    have hlowerEq : lower t = lam gamma := by
      have heval := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam gamma))
        hKroots
      simp only [Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at heval
      rw [hgammaRoot] at heval
      have hmul : (lam gamma - lower t) * (lam gamma - upper t) = 0 := by
        simpa using heval.symm
      have hright : lam gamma - upper t ≠ 0 :=
        sub_ne_zero.mpr (ne_of_lt hgu)
      have hleft : lam gamma - lower t = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hright
      linarith
    have hmass : ∑ i : Fin 6, w i = 1 :=
      sum_sixNodeSignedEndpointWeight hsum gamma beta pivot (s.2, s.1)
    have hnormalSigma :
        (sixNodeExplicitFactorNormal lam w).eval (upper t) = 0 := by
      simpa [w, upper, source,
        sixNodeSignedEndpointTargetCurrentFactorNormal,
        sixNodeSignedEndpointTargetWeight] using hnorm.2.trans hzSigma
    have hreturn : threeStepWeightReturn lam w = w :=
      threeStepWeightReturn_eq_of_deleted_root_single_normal_zero
        hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hwZero
        hlowerEq.symm (by
          change K = (Polynomial.X - Polynomial.C (upper t)) *
            (Polynomial.X - Polynomial.C (lower t))
          rw [hKroots]
          ring) hnormalSigma
    change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot (s.2, s.1) = 0
    simp [sixNodeSignedEndpointUpperRootIncrement,
      sixNodeSignedEndpointReturnedUpperRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients, w, hreturn]

end

end ProofProject
