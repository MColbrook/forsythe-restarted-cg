module

public import ProofProject.SixNodeMovingRootReturn
public import ProofProject.SixNodeActualReturnShear
public import ProofProject.SixNodeActualCurvatureEvaluation

@[expose] public section


/-!
# The transverse first jet of the returned quadratic roots

This module identifies the returned quadratic coefficient curve with phase
two of the actual pure-normal orbit and combines the triangular quadratic
shear with the usual simple-root chain rule.  The shear is retained
explicitly: it vanishes at the root opposite the varied root value because
the affine normal direction vanishes there.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

/-- Along a radial root-value line, the returned quadratic coefficients are
exactly the free coefficients of phase two of the corresponding actual
pure-normal orbit. -/
theorem sixNodeActualReturnedQuadraticCoefficients_smul_eq_phaseTwo
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (e : Fin 2 → ℝ) (s : ℝ) :
    let u := sixNodeAffineFromRootValues rho sigma e
    sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e) =
      fun j : Fin 2 ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 2 s).coeff (j : ℕ) := by
  dsimp only
  have hfibre :
      sixNodeRootValueNormalFibre lam w rho sigma (s • e) =
        sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
          (sixNodePureNormalCoordinateDirection
            (sixNodeAffineFromRootValues rho sigma e)) s := by
    unfold sixNodeRootValueNormalFibre sixNodeCoordinateLine
    rw [sixNodeRootValueCoordinateDirection_apply,
      sixNodeAffineFromRootValues_smul,
      sixNodePureNormalCoordinateDirection_smul]
  unfold sixNodeActualReturnedQuadraticCoefficients
  unfold sixNodeActualFactorCoordinateReturn
  unfold sixNodeActualPureNormalQuadraticPhase
  unfold sixNodeActualPureNormalWeightPhase
  unfold sixNodeActualPureNormalWeightCurve
  rw [hfibre]
  rfl

/-- The returned quadratic coefficient curve along any radial root-value
line has its actual derivative at the base parameter. -/
theorem hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (e : Fin 2 → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e))
      (deriv (fun s : ℝ ↦ sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e)) 0) 0 := by
  have hline : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s • e) 0 := by
    fun_prop
  have houter : ContDiffAt ℝ ⊤
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma)
      ((fun s : ℝ ↦ s • e) 0) := by
    simpa using contDiffAt_sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma
  have hcomp : ContDiffAt ℝ ⊤
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma ∘
          fun s : ℝ ↦ s • e) 0 :=
    houter.comp 0 hline
  change HasDerivAt
    (sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma ∘
        fun s : ℝ ↦ s • e)
    (deriv (sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma ∘
        fun s : ℝ ↦ s • e) 0) 0
  exact (hcomp.differentiableAt (by simp)).hasDerivAt

/-- The phase-two quadratic derivative vanishes at any base root at which
the incoming affine normal direction vanishes. This is the rootwise form
of the triangular `K`-shear. -/
theorem sixNodeActualPureNormalQuadraticPhase_two_deriv_eval_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {u : Polynomial ℝ} (hu : u.natDegree ≤ 1) {t : ℝ}
    (hKt : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0)
    (hut : u.eval t = 0) :
    deriv (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u 2 s).eval t) 0 = 0 := by
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  have hjets := sixNodeActualPureNormal_phaseZero_firstJets
    hlam hw hsum hfixed hcoprime hu
  have hkzero : sixNodeTangentOrbitQuadraticVariation lam w z 0 = 0 := by
    simpa [z] using hjets.2.1
  have huzero : sixNodeTangentOrbitNormalVariation lam w z 0 = u := by
    simpa [z] using hjets.2.2
  have hshear := sixNode_quadraticVariation_tangentTwoStep_shear
    (lam := lam) (w := w) (z := z) hlam hw hfixed
  rw [sixNode_quadraticVariation_return_eq_tangentOrbit_two
    (z := z) hlam hw hfixed] at hshear
  change sixNodeTangentOrbitQuadraticVariation lam w z 2 -
      sixNodeTangentOrbitQuadraticVariation lam w z 0 =
    Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
      sixNodeFactorRemainder (sixNodeExplicitRecoveredQuadratic lam w)
        (sixNodeNodalPolynomial lam *
          sixNodeTangentOrbitNormalVariation lam w z 0) at hshear
  rw [hkzero, huzero, sub_zero] at hshear
  have hshearEval := congrArg (fun K : Polynomial ℝ ↦ K.eval t) hshear
  rw [Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root hKt,
    Polynomial.eval_mul, hut, mul_zero, mul_zero] at hshearEval
  calc
    deriv (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 2 s).eval t) 0 =
        (sixNodeTangentOrbitQuadraticVariation lam w z 2).eval t := by
      simpa [z] using sixNodeActualPureNormalQuadraticPhase_deriv_eval
        hlam hw hsum hfixed hcoprime u (2 : Fin 4) t
    _ = 0 := hshearEval

/-- For a radial root-value curve, if the incoming affine polynomial
vanishes at a base root, then the derivative of the returned quadratic's
value at that root is zero.  In free-coefficient form this is precisely the
linear numerator used by the simple-root chain rule. -/
theorem sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (e : Fin 2 → ℝ) {t : ℝ}
    (hKt : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0)
    (het : (sixNodeAffineFromRootValues rho sigma e).eval t = 0) :
    let c : ℝ → (Fin 2 → ℝ) := fun s ↦
      sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e)
    let dc := deriv c 0
    dc 1 * t + dc 0 = 0 := by
  dsimp only
  let u := sixNodeAffineFromRootValues rho sigma e
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦
    sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let dc := deriv c 0
  let L := sixNodeAffineCoefficientEval t
  have hc : HasDerivAt c dc 0 := by
    simpa [c, dc] using
      hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
        hlam hw hsum hfixed hcoprime rho sigma e
  have hL : HasDerivAt (fun s ↦ L (c s)) (L dc) 0 := by
    change HasDerivAt (L ∘ c) (L dc) 0
    exact L.hasFDerivAt.comp_hasDerivAt 0 hc
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 2 + L (c s)) (L dc) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) (t ^ 2)).add hL using 1 <;>
      first | subsingleton | rfl | norm_num
  have hcoeff (s : ℝ) : c s = fun j : Fin 2 ↦
      (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 2 s).coeff (j : ℕ) := by
    simpa [c, u] using
      sixNodeActualReturnedQuadraticCoefficients_smul_eq_phaseTwo
        hlam hw hsum hfixed hcoprime rho sigma e s
  have hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeActualPureNormalQuadraticPhase
          hlam hw hsum hfixed hcoprime u 2 s) 2 := by
    filter_upwards
      [eventually_sixNodeActualPureNormalWeightPhase_positive_regular
        hlam hw hsum hfixed hcoprime u (2 : Fin 4)] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs.1
  have heval :
      (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 2 s).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 2 + L (c s)) := by
    filter_upwards [hmono] with s hs
    rw [monicQuadratic_eval_eq_coefficients hs]
    rw [show L (c s) = c s 1 * t + c s 0 by
      rfl, hcoeff s]
    norm_num
    ring
  have hphase : HasDerivAt
      (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 2 s).eval t) (L dc) 0 :=
    hexplicit.congr_of_eventuallyEq heval
  have hphaseZero :=
    sixNodeActualPureNormalQuadraticPhase_two_deriv_eval_eq_zero
      hlam hw hsum hfixed hcoprime
      (sixNodeAffineFromRootValues_natDegree_le_one rho sigma e)
      hKt het
  have hLzero : L dc = 0 := by
    rw [← hphase.deriv]
    simpa [u] using hphaseZero
  simpa [L, sixNodeAffineCoefficientEval_apply] using hLzero

/-- Varying only the upper root-value coordinate does not move the returned
lower quadratic root to first order. -/
theorem hasDerivAt_sixNodeActualReturnedLowerRoot_pureUpper
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedLowerRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • ![0, 1]))
      0 0 := by
  let e : Fin 2 → ℝ := ![0, 1]
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦
    sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let dc := deriv c 0
  have hc : HasDerivAt c dc 0 := by
    dsimp [c, dc]
    exact hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
      hlam hw hsum hfixed hcoprime rho sigma e
  have hcbase : c 0 =
      sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    dsimp [c]
    rw [zero_smul,
      sixNodeActualReturnedQuadraticCoefficients_zero]
  have hk0 : c 0 0 = rho * sigma := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : c 0 1 = -(rho + sigma) := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hKrho : (sixNodeExplicitRecoveredQuadratic lam w).eval rho = 0 := by
    rw [hK]
    simp
  have herho : (sixNodeAffineFromRootValues rho sigma e).eval rho = 0 := by
    rw [sixNodeAffineFromRootValues_eval_rho hrs.ne]
    simp [e]
  have hjet : dc 1 * rho + dc 0 = 0 := by
    simpa [c, dc] using
      sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_zero
        hlam hw hsum hfixed hcoprime rho sigma e hKrho herho
  have hroot := HasDerivAt.sixNodeLowerRootOfCoefficients
    hc hk0 hk1 hrs
  rw [hjet, zero_div] at hroot
  change HasDerivAt
    (fun s : ℝ ↦ sixNodeLowerRootOfCoefficients
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • ![0, 1]))) 0 0
  dsimp [c, e] at hroot
  exact hroot

/-- Varying only the lower root-value coordinate does not move the returned
upper quadratic root to first order. -/
theorem hasDerivAt_sixNodeActualReturnedUpperRoot_pureLower
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    HasDerivAt
      (fun s : ℝ ↦ sixNodeActualReturnedUpperRoot
        hlam hw hsum hfixed hcoprime rho sigma (s • ![1, 0]))
      0 0 := by
  let e : Fin 2 → ℝ := ![1, 0]
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦
    sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let dc := deriv c 0
  have hc : HasDerivAt c dc 0 := by
    dsimp [c, dc]
    exact hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
      hlam hw hsum hfixed hcoprime rho sigma e
  have hcbase : c 0 =
      sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    dsimp [c]
    rw [zero_smul,
      sixNodeActualReturnedQuadraticCoefficients_zero]
  have hk0 : c 0 0 = rho * sigma := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : c 0 1 = -(rho + sigma) := by
    rw [hcbase]
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hKsigma :
      (sixNodeExplicitRecoveredQuadratic lam w).eval sigma = 0 := by
    rw [hK]
    simp
  have hesigma :
      (sixNodeAffineFromRootValues rho sigma e).eval sigma = 0 := by
    rw [sixNodeAffineFromRootValues_eval_sigma hrs.ne]
    simp [e]
  have hjet : dc 1 * sigma + dc 0 = 0 := by
    simpa [c, dc] using
      sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_zero
        hlam hw hsum hfixed hcoprime rho sigma e hKsigma hesigma
  have hroot := HasDerivAt.sixNodeUpperRootOfCoefficients
    hc hk0 hk1 hrs
  rw [hjet, zero_div] at hroot
  change HasDerivAt
    (fun s : ℝ ↦ sixNodeUpperRootOfCoefficients
      (sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • ![1, 0]))) 0 0
  dsimp [c, e] at hroot
  exact hroot

end

end ProofProject
