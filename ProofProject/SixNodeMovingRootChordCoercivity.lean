module

public import ProofProject.LocalCoercivity
public import ProofProject.SixNodeMovingRootShear
public import ProofProject.SixNodeRootCurvatureSigns

@[expose] public section


/-!
# Local coercivity of the clean six-node parity chord

The two-step quadratic shear sends an incoming affine normal `U` to
`-(2 / H) rem_K (D U)` in the returned quadratic coefficients. Since the
two roots of `K` avoid the spectral nodes, evaluation at those roots shows
that this linear response is injective. Finite-dimensional local
coercivity then turns that exact first-jet calculation into a local
lower bound.

This is the interior coprime part of the chord estimate in collision identities and the chord estimate. Endpoint gap weights and collision charts are intentionally not
discarded here; they require the separate signed-coordinate argument.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

set_option maxHeartbeats 1000000

/-- A small calculus wrapper: the derivative of a monic quadratic family is
the affine polynomial formed by the derivatives of its two free
coefficients. -/
theorem deriv_eval_monicQuadratic_eq_freeCoefficientDeriv
    {K : ℝ → Polynomial ℝ} {dc : Fin 2 → ℝ} {t : ℝ}
    (hc : HasDerivAt (fun s ↦ fun j : Fin 2 ↦ (K s).coeff (j : ℕ)) dc 0)
    (hmono : ∀ᶠ s in nhds (0 : ℝ), Polynomial.IsMonicOfDegree (K s) 2) :
    deriv (fun s ↦ (K s).eval t) 0 = dc 1 * t + dc 0 := by
  let L := sixNodeAffineCoefficientEval t
  have hL : HasDerivAt
      (fun s ↦ L (fun j : Fin 2 ↦ (K s).coeff (j : ℕ))) (L dc) 0 := by
    change HasDerivAt
      (L ∘ (fun s ↦ fun j : Fin 2 ↦ (K s).coeff (j : ℕ))) (L dc) 0
    exact L.hasFDerivAt.comp_hasDerivAt 0 hc
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 2 + L (fun j : Fin 2 ↦ (K s).coeff (j : ℕ)))
      (L dc) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) (t ^ 2)).add hL using 1 <;>
      first | subsingleton | rfl | norm_num
  have heval : (fun s ↦ (K s).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 2 + L (fun j : Fin 2 ↦ (K s).coeff (j : ℕ))) := by
    filter_upwards [hmono] with s hs
    rw [monicQuadratic_eval_eq_coefficients hs]
    simp [L, sixNodeAffineCoefficientEval_apply]
    ring
  have h := hexplicit.congr_of_eventuallyEq heval
  simpa [L, sixNodeAffineCoefficientEval_apply] using h.deriv

/-- The phase-two recovered quadratic has the exact rootwise shear
derivative along every pure affine-normal line. -/
theorem sixNodeActualPureNormalQuadraticPhase_two_deriv_eval_eq_shear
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
    (hKt : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0) :
    deriv (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u 2 s).eval t) 0 =
      (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (sixNodeNodalPolynomial lam).eval t * u.eval t := by
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  have hjets := sixNodeActualPureNormal_phaseZero_firstJets
    hlam hw hsum hfixed hcoprime hu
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
  have hquad0 : sixNodeTangentOrbitQuadraticVariation lam w z 0 = 0 := by
    simpa [z] using hjets.2.1
  have hnormal0 : sixNodeTangentOrbitNormalVariation lam w z 0 = u := by
    simpa [z] using hjets.2.2
  rw [hquad0, hnormal0, sub_zero] at hshear
  have hshearEval := congrArg (fun K : Polynomial ℝ ↦ K.eval t) hshear
  rw [Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root hKt,
    Polynomial.eval_mul] at hshearEval
  calc
    deriv (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 2 s).eval t) 0 =
        (sixNodeTangentOrbitQuadraticVariation lam w z 2).eval t := by
      simpa [z] using sixNodeActualPureNormalQuadraticPhase_deriv_eval
        hlam hw hsum hfixed hcoprime u (2 : Fin 4) t
    _ = _ := by simpa [mul_assoc] using hshearEval

/-- Exact rootwise form of the transverse quadratic shear.  It strengthens
`sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_zero` by
retaining the value when the incoming affine normal does not vanish at the
chosen root of the recovered quadratic. -/
theorem sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_shear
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
    (hKt : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0) :
    let c : ℝ → (Fin 2 → ℝ) := fun s ↦
      sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma (s • e)
    let dc := deriv c 0
    dc 1 * t + dc 0 =
      (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (sixNodeNodalPolynomial lam).eval t *
          (sixNodeAffineFromRootValues rho sigma e).eval t := by
  dsimp only
  let u := sixNodeAffineFromRootValues rho sigma e
  let K : ℝ → Polynomial ℝ := fun s ↦
    sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u 2 s
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦
    sixNodeActualReturnedQuadraticCoefficients
      hlam hw hsum hfixed hcoprime rho sigma (s • e)
  let dc := deriv c 0
  have hc : HasDerivAt c dc 0 := by
    simpa [c, dc] using
      hasDerivAt_sixNodeActualReturnedQuadraticCoefficients_smul
        hlam hw hsum hfixed hcoprime rho sigma e
  have hcoeff (s : ℝ) : c s = fun j : Fin 2 ↦ (K s).coeff (j : ℕ) := by
    simpa [c, K, u] using
      sixNodeActualReturnedQuadraticCoefficients_smul_eq_phaseTwo
        hlam hw hsum hfixed hcoprime rho sigma e s
  have hcK : HasDerivAt
      (fun s ↦ fun j : Fin 2 ↦ (K s).coeff (j : ℕ)) dc 0 := by
    exact hc.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hcoeff s).symm)
  have hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2 := by
    filter_upwards
      [eventually_sixNodeActualPureNormalWeightPhase_positive_regular
        hlam hw hsum hfixed hcoprime u (2 : Fin 4)] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs.1
  calc
    dc 1 * t + dc 0 = deriv (fun s ↦ (K s).eval t) 0 :=
      (deriv_eval_monicQuadratic_eq_freeCoefficientDeriv hcK hmono).symm
    _ = (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval t * u.eval t := by
      exact sixNodeActualPureNormalQuadraticPhase_two_deriv_eval_eq_shear
        hlam hw hsum hfixed hcoprime
          (sixNodeAffineFromRootValues_natDegree_le_one rho sigma e) hKt
    _ = _ := by rfl

/-- The first derivative of the returned quadratic coefficients in the two
root-value normal variables is injective at every separated positive clean
fixed point. -/
theorem sixNodeActualReturnedQuadraticCoefficients_fderiv_injective
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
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
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    Function.Injective
      (fderiv ℝ
        (sixNodeActualReturnedQuadraticCoefficients
          hord.injective hw hsum hfixed hcoprime rho sigma) 0) := by
  let f := sixNodeActualReturnedQuadraticCoefficients
    hord.injective hw hsum hfixed hcoprime rho sigma
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeActualReturnedQuadraticCoefficients
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp)
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hrs : rho ≠ sigma :=
    (lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1)).ne
  have hKrho : (sixNodeExplicitRecoveredQuadratic lam w).eval rho = 0 := by
    rw [hK]
    simp
  have hKsigma :
      (sixNodeExplicitRecoveredQuadratic lam w).eval sigma = 0 := by
    rw [hK]
    simp
  have hDrho : (sixNodeNodalPolynomial lam).eval rho ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_one_two hord hrho).ne'
  have hDsigma : (sixNodeNodalPolynomial lam).eval sigma ≠ 0 :=
    (sixNodeNodalPolynomial_pos_on_three_four hord hsigma).ne'
  intro e e' hee'
  let d := e - e'
  have hdF : fderiv ℝ f 0 d = 0 := by
    dsimp [d]
    rw [map_sub, hee', sub_self]
  let c : ℝ → (Fin 2 → ℝ) := fun s ↦ f (s • d)
  have hc : HasDerivAt c (fderiv ℝ f 0 d) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • d) d 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := 0)).smul_const d)
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hdc : deriv c 0 = 0 := by
    rw [hc.deriv, hdF]
  have hjetRho :=
    sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_shear
      hord.injective hw hsum hfixed hcoprime rho sigma d hKrho
  have hjetSigma :=
    sixNodeActualReturnedQuadraticCoefficients_radial_rootJet_eq_shear
      hord.injective hw hsum hfixed hcoprime rho sigma d hKsigma
  have hd0 : d 0 = 0 := by
    have hm :
        ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho) * d 0 = 0 := by
      simpa [c, f, hdc, d, mul_assoc,
        sixNodeAffineFromRootValues_eval_rho hrs] using hjetRho.symm
    have hcoef :
        (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval rho ≠ 0 :=
      mul_ne_zero (div_ne_zero (by norm_num) hH.ne') hDrho
    exact (mul_eq_zero.mp hm).resolve_left hcoef
  have hd1 : d 1 = 0 := by
    have hm :
        ((-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma) * d 1 = 0 := by
      simpa [c, f, hdc, d, mul_assoc,
        sixNodeAffineFromRootValues_eval_sigma hrs] using hjetSigma.symm
    have hcoef :
        (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          (sixNodeNodalPolynomial lam).eval sigma ≠ 0 :=
      mul_ne_zero (div_ne_zero (by norm_num) hH.ne') hDsigma
    exact (mul_eq_zero.mp hm).resolve_left hcoef
  have hd : d = 0 := by
    funext i
    fin_cases i
    · exact hd0
    · exact hd1
  exact sub_eq_zero.mp (by simpa [d] using hd)

/-- Interior clean-chart chord coercivity in the returned quadratic
coefficient coordinates.  This is the precise local consequence of the
injective shear; it is reusable independently of any choice of root
sequence. -/
theorem exists_sixNodeActualReturnedQuadraticCoefficients_local_coercivity
    {lam w : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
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
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in nhds (0 : Fin 2 → ℝ),
      c * ‖z‖ ≤
        ‖sixNodeActualReturnedQuadraticCoefficients
            hord.injective hw hsum hfixed hcoprime rho sigma z -
          sixNodeActualReturnedQuadraticCoefficients
            hord.injective hw hsum hfixed hcoprime rho sigma 0‖ := by
  let f := sixNodeActualReturnedQuadraticCoefficients
    hord.injective hw hsum hfixed hcoprime rho sigma
  have hf : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (contDiffAt_sixNodeActualReturnedQuadraticCoefficients
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp) |>.hasFDerivAt
  obtain ⟨c, hc, hbound⟩ :=
    ProofProject.HasFDerivAt.exists_eventually_norm_sub_lower_bound hf
      (sixNodeActualReturnedQuadraticCoefficients_fderiv_injective
        hord hw hsum hfixed hcoprime hK hrho hsigma)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound] with z hz
  simpa [f] using hz

end

end ProofProject
