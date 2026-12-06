module

public import ProofProject.SixNodeExternalMovingRootFiniteMassContinuation
public import ProofProject.SixNodeExternalMovingRootCoreReturn
public import ProofProject.SixNodeCompletionExceptionalAdaptedCocycle

@[expose] public section


/-!
# Physical exceptional coordinates on the moving-root return

The external Taylor expansion in must normalize the returned affine
normal by the two roots of that same finite-external returned core. Freezing
the denominator at the eventual pseudo-orbit gap gives the right value at the
actual external mass, but the wrong zero-external germ. The joint maps below
keep numerator and denominator on one analytic graph.
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 3000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Gap between the two roots recovered from the finite-external
returned core. -/
def sixNodeExternalReturnedMovingRootGapJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeExternalReturnedUpperRootJoint lam eta p -
    sixNodeExternalReturnedLowerRootJoint lam eta p

/-- The upper returned affine normal divided by its own returned root gap.
The physical upper `q` is the negative of this map. -/
def sixNodeExternalReturnedMovingUpperSourceJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeExternalReturnedMovingUpperNormalJoint lam eta p /
    sixNodeExternalReturnedMovingRootGapJoint lam eta p

/-- Reflected lower source response, on the same moving-root graph. -/
def sixNodeExternalReturnedMovingLowerSourceJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeExternalReturnedMovingLowerNormalJoint lam eta p /
    sixNodeExternalReturnedMovingRootGapJoint lam eta p

/-- Upper physical coordinate of the finite-external returned core. -/
def sixNodeExternalReturnedMovingUpperPhysicalQJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  -sixNodeExternalReturnedMovingUpperSourceJoint lam eta p

/-- Reflected physical coordinate. -/
def sixNodeExternalReturnedMovingLowerPhysicalQJoint
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  -sixNodeExternalReturnedMovingLowerSourceJoint lam eta p

theorem contDiffAt_sixNodeExternalReturnedMovingRootGapJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingRootGapJoint lam eta) p := by
  exact
    (contDiffAt_sixNodeExternalReturnedUpperRootJoint eta hlam hregular).sub
      (contDiffAt_sixNodeExternalReturnedLowerRootJoint eta hlam hregular)

theorem contDiffAt_sixNodeExternalReturnedMovingUpperSourceJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hgap : sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingUpperSourceJoint lam eta) p := by
  unfold sixNodeExternalReturnedMovingUpperSourceJoint
  exact
    (contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
      eta hlam hregular).div
      (contDiffAt_sixNodeExternalReturnedMovingRootGapJoint
        eta hlam hregular) hgap

theorem contDiffAt_sixNodeExternalReturnedMovingLowerSourceJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hgap : sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingLowerSourceJoint lam eta) p := by
  unfold sixNodeExternalReturnedMovingLowerSourceJoint
  exact
    (contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
      eta hlam hregular).div
      (contDiffAt_sixNodeExternalReturnedMovingRootGapJoint
        eta hlam hregular) hgap

theorem contDiffAt_sixNodeExternalReturnedMovingUpperPhysicalQJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hgap : sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingUpperPhysicalQJoint lam eta) p := by
  exact (contDiffAt_sixNodeExternalReturnedMovingUpperSourceJoint
    eta hlam hregular hgap).neg

theorem contDiffAt_sixNodeExternalReturnedMovingLowerPhysicalQJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hgap : sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedMovingLowerPhysicalQJoint lam eta) p := by
  exact (contDiffAt_sixNodeExternalReturnedMovingLowerSourceJoint
    eta hlam hregular hgap).neg

/-- At a zero of the numerator, differentiating a quotient contributes no
derivative of its denominator. -/
theorem fderiv_fun_div_apply_of_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (v : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : f x = 0) (hgx : g x ≠ 0) :
    (fderiv ℝ (fun y ↦ f y / g y) x) v =
      (fderiv ℝ f x) v / g x := by
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x :=
    hg.inv hgx
  rw [show (fun y ↦ f y / g y) =
      (fun y ↦ f y * (g y)⁻¹) by rfl]
  rw [fderiv_fun_mul hf hginv]
  simp only [hfx, zero_smul, zero_add, ContinuousLinearMap.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- On a fixed sheet the upper physical source derivative is exactly the
moving-normal derivative divided by the positive returned gap. -/
theorem fderiv_sixNodeExternalReturnedMovingUpperSourceJoint_apply_of_normal_zero
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hgap : sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0)
    (hnormal : sixNodeExternalReturnedMovingUpperNormalJoint lam eta p = 0)
    (v : SixNodeExternalReturnPoint κ) :
    (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperSourceJoint lam eta) p) v =
    (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p) v /
        sixNodeExternalReturnedMovingRootGapJoint lam eta p := by
  unfold sixNodeExternalReturnedMovingUpperSourceJoint
  have hnormalDiff : DifferentiableAt ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p :=
    (contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
      eta hlam hregular).differentiableAt (by norm_num)
  have hgapDiff : DifferentiableAt ℝ
      (sixNodeExternalReturnedMovingRootGapJoint lam eta) p :=
    (contDiffAt_sixNodeExternalReturnedMovingRootGapJoint
      eta hlam hregular).differentiableAt (by norm_num)
  exact fderiv_fun_div_apply_of_eq_zero
    (f := sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
    (g := sixNodeExternalReturnedMovingRootGapJoint lam eta)
    v hnormalDiff hgapDiff hnormal hgap

/-- Reflected derivative identity. -/
theorem fderiv_sixNodeExternalReturnedMovingLowerSourceJoint_apply_of_normal_zero
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedMovingRootRegular lam eta p)
    (hgap : sixNodeExternalReturnedMovingRootGapJoint lam eta p ≠ 0)
    (hnormal : sixNodeExternalReturnedMovingLowerNormalJoint lam eta p = 0)
    (v : SixNodeExternalReturnPoint κ) :
    (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerSourceJoint lam eta) p) v =
    (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p) v /
        sixNodeExternalReturnedMovingRootGapJoint lam eta p := by
  unfold sixNodeExternalReturnedMovingLowerSourceJoint
  have hnormalDiff : DifferentiableAt ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p :=
    (contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
      eta hlam hregular).differentiableAt (by norm_num)
  have hgapDiff : DifferentiableAt ℝ
      (sixNodeExternalReturnedMovingRootGapJoint lam eta) p :=
    (contDiffAt_sixNodeExternalReturnedMovingRootGapJoint
      eta hlam hregular).differentiableAt (by norm_num)
  exact fderiv_fun_div_apply_of_eq_zero
    (f := sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
    (g := sixNodeExternalReturnedMovingRootGapJoint lam eta)
    v hnormalDiff hgapDiff hnormal hgap

/-! ## Exact returned-root sampling -/

/-- A positive common rescaling of a core weight does not change the two
roots recovered from the returned chart. -/
theorem sixNodeExternalReturnedRootsJoint_eq_of_chart_const_mul
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ} {c rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hchart : sixNodeExternalReturnedCoreJointChart lam eta p =
      fun i ↦ c * w i)
    (hfactor : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    sixNodeExternalReturnedLowerRootJoint lam eta p = rho ∧
      sixNodeExternalReturnedUpperRootJoint lam eta p = sigma := by
  have hKscale : sixNodeExplicitRecoveredQuadratic lam
        (fun i ↦ c * w i) =
      sixNodeExplicitRecoveredQuadratic lam w :=
    sixNodeExplicitRecoveredQuadratic_const_mul_of_positive
      hlam hw hc
  constructor
  · unfold sixNodeExternalReturnedLowerRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hchart]
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * w i)).coeff 0 = _
      rw [hKscale, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * w i)).coeff 1 = _
      rw [hKscale, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs
  · unfold sixNodeExternalReturnedUpperRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hchart]
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * w i)).coeff 0 = _
      rw [hKscale, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * w i)).coeff 1 = _
      rw [hKscale, hfactor]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact hrs

namespace SixNodePseudoOrbitFactorSequenceData

/-- At zero external mass, the roots in the moving-root chart are
the labelled roots of the exact two-block core return. -/
theorem externalReturnedRootsJoint_zero_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (eta : κ → ℝ)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedLowerRootJoint lam eta ((w n, t), 0) =
        rhoReturn n ∧
      sixNodeExternalReturnedUpperRootJoint lam eta ((w n, t), 0) =
        sigmaReturn n := by
  let u : Fin 6 → ℝ := threeStepWeightMap lam (w n)
  let v : Fin 6 → ℝ := threeStepWeightReturn lam (w n)
  let H : ℝ := threeStepWeightEnergy lam (w n)
  let J : ℝ := threeStepWeightEnergy lam u
  let c : ℝ := J / H
  have hw (i : Fin 6) : 0 < w n i := by
    simpa using (data.block n).weight_positive (0 : Fin 4) i
  have hu (i : Fin 6) : 0 < u i := by
    simpa [u, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (1 : Fin 4) i
  have hv (i : Fin 6) : 0 < v i := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (2 : Fin 4) i
  have hHpos : 0 < H := by
    simpa [H] using
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hJpos : 0 < J := by
    simpa [J, u] using
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hu
  have hc : 0 < c := div_pos hJpos hHpos
  have hdetMap : (finiteMomentGram 3 lam u).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hu
  have hrawEq : threeStepUnnormalizedNextWeight lam (w n) =
      fun i ↦ H * u i := by
    have hHne : threeStepWeightEnergy lam (w n) ≠ 0 := by
      simpa [H] using hHpos.ne'
    funext i
    dsimp [H, u, threeStepUnnormalizedNextWeight, threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval]
    field_simp [hHne]
  have hrawPos (i : Fin 6) :
      0 < threeStepUnnormalizedNextWeight lam (w n) i := by
    rw [hrawEq]
    exact mul_pos hHpos (hu i)
  have hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hrawPos
  have hchart : sixNodeExternalReturnedCoreJointChart
      lam eta ((w n, t), 0) = fun i ↦ c * v i := by
    change sixNodeExternalReturnedCoreChart lam eta (w n) 0 = _
    simpa [c, J, H, u, v] using
      sixNodeExternalReturnedCoreChart_zero_eq_mul_return
        eta hHpos.ne' hdetMap hdetRaw hJpos.ne'
  have hfactor := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hrs : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  exact sixNodeExternalReturnedRootsJoint_eq_of_chart_const_mul
    eta hord.injective hv hc hchart hfactor hrs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At the actual completion-external mass, the same joint roots are the
labelled roots of the next pseudo-orbit block. -/
theorem externalReturnedRootsJoint_eq_next
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    {hlam : Function.Injective lam}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (n : ℕ) (t : ℝ) :
    let mu := orderedCompletionSpectrum hlam completion hcard
    let p : SixNodeExternalReturnPoint ι :=
      ((orderedCompletionRetraction hlam completion hcard (N + n), t),
        sixNodeCompletionExternalMass completion (N + n))
    sixNodeExternalReturnedLowerRootJoint mu lam p = rho (n + 1) ∧
      sixNodeExternalReturnedUpperRootJoint mu lam p = sigma (n + 1) := by
  dsimp only
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam completion hcard
  let m : ℕ := N + n
  let c : ℝ := sixNodeCompletionExternalReturnScale
    hlam completion hcard m
  let wNext : Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard (m + 1)
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  have hc : 0 < c :=
    sixNodeCompletionExternalReturnScale_pos
      hlam hblock hnonzero completion hcard m
  have hwNext (j : Fin 6) : 0 < wNext j := by
    dsimp only [wNext]
    apply completion.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k i ↦ ?_) hcard (m + 1) j
    exact pow_ne_zero 2 (hnonzero k i)
  have hchart :
      sixNodeExternalReturnedCoreJointChart
          mu lam
          ((orderedCompletionRetraction hlam completion hcard m, t),
            sixNodeCompletionExternalMass completion m) =
        fun j ↦ c * wNext j := by
    simpa [sixNodeExternalReturnedCoreJointChart, mu, m, c, wNext] using
      sixNodeExternalReturnedCoreChart_completion_eq_scale_next
        hlam hblock hnonzero completion hcard m
  have hfactor : sixNodeExplicitRecoveredQuadratic mu wNext =
      (Polynomial.X - Polynomial.C (rho (n + 1))) *
        (Polynomial.X - Polynomial.C (sigma (n + 1))) := by
    simpa [mu, wNext, m, Nat.add_assoc] using
      factorData.explicitRecoveredQuadratic_factorization hmu (n + 1)
  have hrs : rho (n + 1) < sigma (n + 1) :=
    (factorData.root0 (n + 1)).2.1.2.trans
      ((orderedCompletionSpectrum_strictMono
        hlam completion hcard (by decide)).trans
          (factorData.root0 (n + 1)).2.2.1)
  simpa [mu, m] using
    (sixNodeExternalReturnedRootsJoint_eq_of_chart_const_mul
      (κ := ι) lam hmu hwNext hc hchart hfactor hrs)

/-- Zero-external returned gap in factor coordinates. -/
theorem externalReturnedMovingRootGapJoint_zero_eq_returnedGap
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (eta : κ → ℝ)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingRootGapJoint
        lam eta ((w n, t), 0) = sigmaReturn n - rhoReturn n := by
  obtain ⟨hlower, hupper⟩ :=
    data.externalReturnedRootsJoint_zero_eq_returned hord eta n t
  unfold sixNodeExternalReturnedMovingRootGapJoint
  rw [hlower, hupper]

/-- Actual finite-external returned gap is the next pseudo-orbit gap. -/
theorem externalReturnedMovingRootGapJoint_eq_nextGap
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    {hlam : Function.Injective lam}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingRootGapJoint
        (orderedCompletionSpectrum hlam completion hcard) lam
        ((orderedCompletionRetraction hlam completion hcard (N + n), t),
          sixNodeCompletionExternalMass completion (N + n)) =
      sigma (n + 1) - rho (n + 1) := by
  obtain ⟨hlower, hupper⟩ :=
    factorData.externalReturnedRootsJoint_eq_next hblock hnonzero n t
  unfold sixNodeExternalReturnedMovingRootGapJoint
  rw [hlower, hupper]

/-- The upper zero-external coordinate uses the exact returned
gap, with no pseudo-orbit denominator left over. -/
theorem externalReturnedMovingUpperPhysicalQJoint_zero_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (eta : κ → ℝ)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingUpperPhysicalQJoint
        lam eta ((w n, t), 0) =
      -data.upperReturnedNormal n / (sigmaReturn n - rhoReturn n) := by
  unfold sixNodeExternalReturnedMovingUpperPhysicalQJoint
    sixNodeExternalReturnedMovingUpperSourceJoint
  rw [data.externalReturnedMovingUpperNormalJoint_zero_eq_returned
      hord eta n t,
    data.externalReturnedMovingRootGapJoint_zero_eq_returnedGap
      hord eta n t]
  ring

/-- Reflected zero-external coordinate. -/
theorem externalReturnedMovingLowerPhysicalQJoint_zero_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (eta : κ → ℝ)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingLowerPhysicalQJoint
        lam eta ((w n, t), 0) =
      -data.lowerReturnedNormal n / (sigmaReturn n - rhoReturn n) := by
  unfold sixNodeExternalReturnedMovingLowerPhysicalQJoint
    sixNodeExternalReturnedMovingLowerSourceJoint
  rw [data.externalReturnedMovingLowerNormalJoint_zero_eq_returned
      hord eta n t,
    data.externalReturnedMovingRootGapJoint_zero_eq_returnedGap
      hord eta n t]
  ring

/-- The upper joint coordinate at the actual external mass is
the next physical `q`. -/
theorem externalReturnedMovingUpperPhysicalQJoint_eq_next
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    {hlam : Function.Injective lam}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingUpperPhysicalQJoint
        (orderedCompletionSpectrum hlam completion hcard) lam
        ((orderedCompletionRetraction hlam completion hcard (N + n), t),
          sixNodeCompletionExternalMass completion (N + n)) =
      factorData.upperExceptionalPhysicalQ (n + 1) := by
  have hnormal := factorData.externalReturnedMovingUpperNormalJoint_eq_nextIncoming
    hblock hnonzero n t
  have hgap := factorData.externalReturnedMovingRootGapJoint_eq_nextGap
    hblock hnonzero n t
  unfold sixNodeExternalReturnedMovingUpperPhysicalQJoint
    sixNodeExternalReturnedMovingUpperSourceJoint
    SixNodePseudoOrbitFactorSequenceData.upperExceptionalPhysicalQ
  rw [hnormal, hgap]
  ring

/-- Reflected actual-mass sampling identity. -/
theorem externalReturnedMovingLowerPhysicalQJoint_eq_next
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    {hlam : Function.Injective lam}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingLowerPhysicalQJoint
        (orderedCompletionSpectrum hlam completion hcard) lam
        ((orderedCompletionRetraction hlam completion hcard (N + n), t),
          sixNodeCompletionExternalMass completion (N + n)) =
      factorData.lowerExceptionalPhysicalQ (n + 1) := by
  have hnormal := factorData.externalReturnedMovingLowerNormalJoint_eq_nextIncoming
    hblock hnonzero n t
  have hgap := factorData.externalReturnedMovingRootGapJoint_eq_nextGap
    hblock hnonzero n t
  unfold sixNodeExternalReturnedMovingLowerPhysicalQJoint
    sixNodeExternalReturnedMovingLowerSourceJoint
    SixNodePseudoOrbitFactorSequenceData.lowerExceptionalPhysicalQ
  rw [hnormal, hgap]
  ring

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
