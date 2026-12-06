module

public import ProofProject.SixNodeMovingRootChordCoercivity

@[expose] public section


/-!
# Interior weight-space chord coercivity for the six-node return

The returned quadratic coefficients are smooth functions of the returned
squared weight.  Their injective transverse first jet therefore forces the
first jet of the returned squared weight itself to be injective.  This gives
the clean interior weight-space version of the local chord estimate.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

set_option maxHeartbeats 1000000

/-- The actual returned squared weight along the root-value normal fibre. -/
noncomputable def sixNodeActualReturnedWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 6 → ℝ :=
  threeStepWeightReturn lam
    (sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime
        (sixNodeRootValueNormalFibre lam w rho sigma z))

/-- The reconstructed input squared weight on the same normal fibre. -/
noncomputable def sixNodeActualInputWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 6 → ℝ :=
  sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime
      (sixNodeRootValueNormalFibre lam w rho sigma z)

/-- The same-parity squared-weight chord on the normal fibre. -/
noncomputable def sixNodeActualReturnWeightChord
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 6 → ℝ :=
  sixNodeActualReturnedWeight
      hlam hw hsum hfixed hcoprime rho sigma z -
    sixNodeActualInputWeight
      hlam hw hsum hfixed hcoprime rho sigma z

theorem sixNodeActualReturnedQuadraticCoefficients_eq_weight_coordinates
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) (z : Fin 2 → ℝ) :
    sixNodeActualReturnedQuadraticCoefficients
        hlam hw hsum hfixed hcoprime rho sigma z =
      sixNodeExplicitRecoveredQuadraticCoefficients lam
        (sixNodeActualReturnedWeight
          hlam hw hsum hfixed hcoprime rho sigma z) := by
  rfl

@[simp]
theorem sixNodeActualReturnedWeight_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    sixNodeActualReturnedWeight
        hlam hw hsum hfixed hcoprime rho sigma 0 = w := by
  unfold sixNodeActualReturnedWeight
  rw [sixNodeRootValueNormalFibre_zero,
    sixNodeActualCoordinateWeight_base,
    threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
      hlam hw hfixed]

theorem contDiffAt_sixNodeActualReturnedWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualReturnedWeight
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  let W := fun z : Fin 2 → ℝ ↦
    sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime
        (sixNodeRootValueNormalFibre lam w rho sigma z)
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    have houter := contDiffAt_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime
    have houter' : ContDiffAt ℝ ⊤
        (sixNodeActualCoordinateWeight
          hlam hw hsum hfixed hcoprime)
        (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
      simpa using houter
    exact houter'.comp 0
      (contDiffAt_sixNodeRootValueNormalFibre lam w rho sigma)
  have hWzero : W 0 = w := by
    simp [W]
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hreturn : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam) w :=
    contDiffAt_threeStepWeightReturn lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw)
      (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos)
      (sixNode_threeStepWeightEnergy_pos_of_positive
        hlam hnextPos).ne'
  have hreturn' : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam) (W 0) := by
    rw [hWzero]
    exact hreturn
  change ContDiffAt ℝ ⊤
    (fun z : Fin 2 → ℝ ↦ threeStepWeightReturn lam (W z)) 0
  exact hreturn'.comp 0 hW

theorem contDiffAt_sixNodeActualInputWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualInputWeight
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  have houter := contDiffAt_sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime
  have houter' : ContDiffAt ℝ ⊤
      (sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime)
      (sixNodeRootValueNormalFibre lam w rho sigma 0) := by
    simpa using houter
  change ContDiffAt ℝ ⊤
    (fun z : Fin 2 → ℝ ↦
      sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeRootValueNormalFibre lam w rho sigma z)) 0
  exact houter'.comp 0
    (contDiffAt_sixNodeRootValueNormalFibre lam w rho sigma)

theorem contDiffAt_sixNodeActualReturnWeightChord
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualReturnWeightChord
        hlam hw hsum hfixed hcoprime rho sigma) 0 := by
  exact (contDiffAt_sixNodeActualReturnedWeight
      hlam hw hsum hfixed hcoprime rho sigma).sub
    (contDiffAt_sixNodeActualInputWeight
      hlam hw hsum hfixed hcoprime rho sigma)

/-- Along the reconstructed normal fibre, the input recovered quadratic
coefficients are locally equal to the fixed-base coefficients. -/
theorem eventually_sixNodeActualInputWeight_quadraticCoefficients_eq_base
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (rho sigma : ℝ) :
    ∀ᶠ z in nhds (0 : Fin 2 → ℝ),
      sixNodeExplicitRecoveredQuadraticCoefficients lam
          (sixNodeActualInputWeight
            hlam hw hsum hfixed hcoprime rho sigma z) =
        sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let fibre := sixNodeRootValueNormalFibre lam w rho sigma
  have hfibre : Tendsto fibre (nhds (0 : Fin 2 → ℝ)) (nhds a) := by
    have h := (contDiffAt_sixNodeRootValueNormalFibre
      lam w rho sigma).continuousAt.tendsto
    simpa [a, fibre] using h
  have hright := hfibre.eventually
    (eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
      hlam hw hsum hfixed hcoprime)
  filter_upwards [hright] with z hz
  have hK := congrArg
    (fun x : SixNodeFactorCoordinateSpace ↦ x.2.1) hz
  simpa [sixNodeActualInputWeight, fibre, a,
    sixNodeExplicitFactorCoordinates,
    sixNodeRootValueNormalFibre,
    sixNodeRootValueCoordinateDirection_apply,
    sixNodePureNormalCoordinateDirection] using hK

/-- The transverse derivative of the returned squared weight is injective.
It is enough to postcompose it with the recovered-quadratic coordinates,
whose derivative is the already identified shear. -/
theorem sixNodeActualReturnedWeight_fderiv_injective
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
        (sixNodeActualReturnedWeight
          hord.injective hw hsum hfixed hcoprime rho sigma) 0) := by
  let g := sixNodeActualReturnedWeight
    hord.injective hw hsum hfixed hcoprime rho sigma
  let q := sixNodeExplicitRecoveredQuadraticCoefficients lam
  let f := sixNodeActualReturnedQuadraticCoefficients
    hord.injective hw hsum hfixed hcoprime rho sigma
  have hg : DifferentiableAt ℝ g 0 :=
    (contDiffAt_sixNodeActualReturnedWeight
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp)
  have hgzero : g 0 = w := by simp [g]
  have hq : DifferentiableAt ℝ q (g 0) := by
    rw [hgzero]
    exact (by
      rw [differentiableAt_pi]
      intro j
      exact
        (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
          hord.injective hw j).differentiableAt (by simp))
  have hfcomp : f = q ∘ g := by
    funext z
    exact sixNodeActualReturnedQuadraticCoefficients_eq_weight_coordinates
      hord.injective hw hsum hfixed hcoprime rho sigma z
  have hfinj : Function.Injective (fderiv ℝ f 0) :=
    sixNodeActualReturnedQuadraticCoefficients_fderiv_injective
      hord hw hsum hfixed hcoprime hK hrho hsigma
  intro e e' hee'
  change fderiv ℝ g 0 e = fderiv ℝ g 0 e' at hee'
  apply hfinj
  rw [hfcomp, fderiv_comp 0 hq hg]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hee']

/-- The first derivative of the same-parity squared-weight chord is
injective in the two root-normal values. The input recovered quadratic is
locally constant on this fibre, so postcomposition by its coordinate map
recovers exactly the transverse quadratic shear. -/
theorem sixNodeActualReturnWeightChord_fderiv_injective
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
        (sixNodeActualReturnWeightChord
          hord.injective hw hsum hfixed hcoprime rho sigma) 0) := by
  let g := sixNodeActualReturnedWeight
    hord.injective hw hsum hfixed hcoprime rho sigma
  let h := sixNodeActualInputWeight
    hord.injective hw hsum hfixed hcoprime rho sigma
  let chord := sixNodeActualReturnWeightChord
    hord.injective hw hsum hfixed hcoprime rho sigma
  let q := sixNodeExplicitRecoveredQuadraticCoefficients lam
  let f := sixNodeActualReturnedQuadraticCoefficients
    hord.injective hw hsum hfixed hcoprime rho sigma
  let k : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦
    q (g z) - q (h z)
  have hg : DifferentiableAt ℝ g 0 :=
    (contDiffAt_sixNodeActualReturnedWeight
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp)
  have hh : DifferentiableAt ℝ h 0 :=
    (contDiffAt_sixNodeActualInputWeight
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp)
  have hchord : DifferentiableAt ℝ chord 0 :=
    (contDiffAt_sixNodeActualReturnWeightChord
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp)
  have hgzero : g 0 = w := by simp [g]
  have hhzero : h 0 = w := by
    simp [h, sixNodeActualInputWeight]
  have hq : DifferentiableAt ℝ q w := by
    rw [differentiableAt_pi]
    intro j
    exact
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
        hord.injective hw j).differentiableAt (by simp)
  have hqgF : HasFDerivAt (q ∘ g)
      ((fderiv ℝ q w).comp (fderiv ℝ g 0)) 0 := by
    have hq' : HasFDerivAt q (fderiv ℝ q w) (g 0) := by
      rw [hgzero]
      exact hq.hasFDerivAt
    exact hq'.comp 0 hg.hasFDerivAt
  have hqhF : HasFDerivAt (q ∘ h)
      ((fderiv ℝ q w).comp (fderiv ℝ h 0)) 0 := by
    have hq' : HasFDerivAt q (fderiv ℝ q w) (h 0) := by
      rw [hhzero]
      exact hq.hasFDerivAt
    exact hq'.comp 0 hh.hasFDerivAt
  have hkF : HasFDerivAt k
      ((fderiv ℝ q w).comp (fderiv ℝ g 0) -
        (fderiv ℝ q w).comp (fderiv ℝ h 0)) 0 := by
    simpa [k, Function.comp_def] using hqgF.sub hqhF
  have hchordF : HasFDerivAt chord
      (fderiv ℝ g 0 - fderiv ℝ h 0) 0 := by
    simpa [chord, sixNodeActualReturnWeightChord] using
      hg.hasFDerivAt.sub hh.hasFDerivAt
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeActualReturnedQuadraticCoefficients
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp)
  have hlocal : k =ᶠ[nhds (0 : Fin 2 → ℝ)]
      (fun z ↦ f z - q w) := by
    filter_upwards
      [eventually_sixNodeActualInputWeight_quadraticCoefficients_eq_base
        hord.injective hw hsum hfixed hcoprime rho sigma] with z hz
    dsimp [k]
    have hz' : q (h z) = q w := by
      simpa [q, h] using hz
    rw [hz']
    have hret : f z = q (g z) := by
      simpa [f, q, g] using
        sixNodeActualReturnedQuadraticCoefficients_eq_weight_coordinates
          hord.injective hw hsum hfixed hcoprime rho sigma z
    rw [hret]
  have hk_eq : fderiv ℝ k 0 = fderiv ℝ f 0 := by
    rw [hlocal.fderiv_eq]
    simpa using (hf.hasFDerivAt.sub_const (q w)).fderiv
  have hk_apply (e : Fin 2 → ℝ) :
      fderiv ℝ k 0 e =
        fderiv ℝ q w (fderiv ℝ chord 0 e) := by
    rw [hkF.fderiv, hchordF.fderiv]
    simp only [ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, map_sub]
  have hfinj : Function.Injective (fderiv ℝ f 0) :=
    sixNodeActualReturnedQuadraticCoefficients_fderiv_injective
      hord hw hsum hfixed hcoprime hK hrho hsigma
  intro e e' hee'
  change fderiv ℝ chord 0 e = fderiv ℝ chord 0 e' at hee'
  apply hfinj
  rw [← hk_eq, hk_apply e, hk_apply e', hee']

/-- Clean interior coercivity for the returned squared-weight response from
the fixed base. -/
theorem exists_sixNodeActualReturnedWeight_local_coercivity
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
        ‖sixNodeActualReturnedWeight
            hord.injective hw hsum hfixed hcoprime rho sigma z - w‖ := by
  let g := sixNodeActualReturnedWeight
    hord.injective hw hsum hfixed hcoprime rho sigma
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    (contDiffAt_sixNodeActualReturnedWeight
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp) |>.hasFDerivAt
  obtain ⟨c, hc, hbound⟩ :=
    ProofProject.HasFDerivAt.exists_eventually_norm_sub_lower_bound hg
      (sixNodeActualReturnedWeight_fderiv_injective
        hord hw hsum hfixed hcoprime hK hrho hsigma)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound] with z hz
  simpa [g] using hz

/-- Clean interior coercivity for the returned-minus-input
squared-weight chord on the root-value normal fibre. -/
theorem exists_sixNodeActualReturnWeightChord_local_coercivity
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
        ‖sixNodeActualReturnWeightChord
            hord.injective hw hsum hfixed hcoprime rho sigma z‖ := by
  let chord := sixNodeActualReturnWeightChord
    hord.injective hw hsum hfixed hcoprime rho sigma
  have hchord : HasFDerivAt chord (fderiv ℝ chord 0) 0 :=
    (contDiffAt_sixNodeActualReturnWeightChord
      hord.injective hw hsum hfixed hcoprime rho sigma).differentiableAt
        (by simp) |>.hasFDerivAt
  obtain ⟨c, hc, hbound⟩ :=
    ProofProject.HasFDerivAt.exists_eventually_norm_sub_lower_bound hchord
      (sixNodeActualReturnWeightChord_fderiv_injective
        hord hw hsum hfixed hcoprime hK hrho hsigma)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound] with z hz
  simpa [chord, sixNodeActualReturnWeightChord,
    sixNodeActualInputWeight] using hz

end

end ProofProject
