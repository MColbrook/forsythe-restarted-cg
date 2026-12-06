module

public import ProofProject.SixNodeActualCurvatureResponseBridge
public import ProofProject.SixNodeActualReturnShear
public import ProofProject.SixNodeRootValueSecondJet

@[expose] public section


/-!
# Evaluation of the actual clean six-node root curvature

This module specializes the abstract three-phase half-jet cancellation to
the scalar pure-normal coordinate curves furnished by the actual local
factor chart.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

/-! ## Scalar differentiation along a general weight curve -/

theorem hasDerivAt_monicCubicFamily_eval_comp_curve
    {F : (Fin 6 → ℝ) → Polynomial ℝ}
    {W : ℝ → Fin 6 → ℝ} {w z : Fin 6 → ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (hmono : ∀ v, Polynomial.IsMonicOfDegree (F v) 3)
    (hdiff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (F (W s)).eval t)
      ((sixNodeCubicDirectionalVariation F w z).eval t) 0 := by
  have hc (j : Fin 3) : HasDerivAt
      (fun s ↦ (F (W s)).coeff (j : ℕ))
      ((fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z) 0 := by
    exact (hdiff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hW hWzero.symm
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 3 + (F (W s)).coeff 2 * t ^ 2 +
        (F (W s)).coeff 1 * t + (F (W s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 2) w) z) * t ^ 2 +
        ((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 := by
    convert (((hasDerivAt_const (x := (0 : ℝ)) (t ^ 3)).add
      ((hc (2 : Fin 3)).mul_const (t ^ 2))).add
        ((hc (1 : Fin 3)).mul_const t)).add (hc (0 : Fin 3)) using 1 <;>
      first | subsingleton | rfl | norm_num
  have heq : (fun s ↦ (F (W s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 3 + (F (W s)).coeff 2 * t ^ 2 +
        (F (W s)).coeff 1 * t + (F (W s)).coeff 0) :=
    Filter.Eventually.of_forall fun s ↦ monicCubic_eval_eq_coefficients
      (hmono (W s)) t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeCubicDirectionalVariation]

theorem hasDerivAt_monicQuadraticFamily_eval_comp_curve
    {F : (Fin 6 → ℝ) → Polynomial ℝ}
    {W : ℝ → Fin 6 → ℝ} {w z : Fin 6 → ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (F (W s)) 2)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (F (W s)).eval t)
      ((sixNodeMonicQuadraticDirectionalVariation F w z).eval t) 0 := by
  have hc (j : Fin 2) : HasDerivAt
      (fun s ↦ (F (W s)).coeff (j : ℕ))
      ((fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z) 0 := by
    exact (hdiff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hW hWzero.symm
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 2 + (F (W s)).coeff 1 * t + (F (W s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (t ^ 2)).add
      ((hc (1 : Fin 2)).mul_const t)).add (hc (0 : Fin 2)) using 1 <;>
      first | subsingleton | rfl | norm_num
  have heq : (fun s ↦ (F (W s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ t ^ 2 + (F (W s)).coeff 1 * t +
        (F (W s)).coeff 0) := by
    filter_upwards [hmono] with s hs
    exact monicQuadratic_eval_eq_coefficients hs t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeMonicQuadraticDirectionalVariation]

theorem hasDerivAt_affinePolynomialFamily_eval_comp_curve
    {F : (Fin 6 → ℝ) → Polynomial ℝ}
    {W : ℝ → Fin 6 → ℝ} {w z : Fin 6 → ℝ}
    (hW : HasDerivAt W z 0) (hWzero : W 0 = w)
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (F (W s)).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (F v).coeff (j : ℕ)) w)
    (t : ℝ) :
    HasDerivAt (fun s ↦ (F (W s)).eval t)
      ((sixNodeAffinePolynomialDirectionalVariation F w z).eval t) 0 := by
  have hc (j : Fin 2) : HasDerivAt
      (fun s ↦ (F (W s)).coeff (j : ℕ))
      ((fderiv ℝ (fun v ↦ (F v).coeff (j : ℕ)) w) z) 0 := by
    exact (hdiff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hW hWzero.symm
  have hexplicit : HasDerivAt
      (fun s ↦ (F (W s)).coeff 1 * t + (F (W s)).coeff 0)
      (((fderiv ℝ (fun v ↦ (F v).coeff 1) w) z) * t +
        ((fderiv ℝ (fun v ↦ (F v).coeff 0) w) z)) 0 :=
    ((hc (1 : Fin 2)).mul_const t).add (hc (0 : Fin 2))
  have heq : (fun s ↦ (F (W s)).eval t) =ᶠ[nhds 0]
      (fun s ↦ (F (W s)).coeff 1 * t + (F (W s)).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  apply (hexplicit.congr_of_eventuallyEq heq).congr_deriv
  simp [sixNodeAffinePolynomialDirectionalVariation]

/-! ## Exact phase-zero coordinates -/

/-- The actual reconstructed weight has exactly the prescribed factor
coordinates along the pure-normal coordinate line, for all sufficiently
small parameters. -/
theorem eventually_sixNodeActualPureNormalWeightCurve_coordinates
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) :
    ∀ᶠ s in nhds (0 : ℝ),
      sixNodeExplicitFactorCoordinates lam
          (sixNodeActualPureNormalWeightCurve
            hlam hw hsum hfixed hcoprime u s) =
        sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
          (sixNodePureNormalCoordinateDirection u) s := by
  have hline : Tendsto
      (sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection u))
      (nhds 0) (nhds (sixNodeExplicitFactorCoordinates lam w)) := by
    simpa [sixNodeCoordinateLine] using
      (hasDerivAt_sixNodeCoordinateLine
        (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection u)).continuousAt.tendsto
  exact hline.eventually
    (eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
      hlam hw hsum hfixed hcoprime)

theorem sixNodeActualPureNormalWeightPhase_zero_eq_even_or_odd
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 = w ∨
      sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 =
          threeStepWeightMap lam w := by
  have hvalues := sixNodeActualPureNormalWeightPhase_zero_values
    hlam hw hsum hfixed hcoprime u
  fin_cases n
  · exact Or.inl hvalues.1
  · exact Or.inr hvalues.2.1
  · exact Or.inl hvalues.2.2.1
  · exact Or.inr hvalues.2.2.2

/-- Every reconstructed phase stays in the positive regular factor chart
near the base parameter. -/
theorem eventually_sixNodeActualPureNormalWeightPhase_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    ∀ᶠ s in nhds (0 : ℝ),
      (∀ i, 0 < sixNodeActualPureNormalWeightPhase
          hlam hw hsum hfixed hcoprime u (n : ℕ) s i) ∧
      (∀ i, threeStepWeightEval lam
          (sixNodeActualPureNormalWeightPhase
            hlam hw hsum hfixed hcoprime u (n : ℕ) s) (lam i) ≠ 0) := by
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    simpa [W] using contDiffAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have heval₀ := sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    hlam hw hfixed
  have heval₁ := sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    hlam hw₁ hfixed₁
  have hbase : W 0 = w ∨ W 0 = threeStepWeightMap lam w := by
    simpa [W] using sixNodeActualPureNormalWeightPhase_zero_eq_even_or_odd
      hlam hw hsum hfixed hcoprime u n
  have hbasePos : ∀ i, 0 < W 0 i := by
    rcases hbase with hb | hb
    · simpa [hb] using hw
    · simpa [hb] using hw₁
  have hbaseRegular : ∀ i,
      threeStepWeightEval lam (W 0) (lam i) ≠ 0 := by
    rcases hbase with hb | hb
    · simpa [hb] using heval₀
    · simpa [hb] using heval₁
  have hpos : ∀ᶠ s in nhds (0 : ℝ), ∀ i, 0 < W s i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun s ↦ W s i) (nhds 0) (nhds (W 0 i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i (W 0)).tendsto.comp hW.continuousAt.tendsto
    exact hi.eventually (eventually_gt_nhds (hbasePos i))
  have hregular : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      threeStepWeightEval lam (W s) (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hdet : (finiteMomentGram 3 lam (W 0)).det ≠ 0 :=
      sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
    have hi : Tendsto
        (fun s ↦ threeStepWeightEval lam (W s) (lam i))
        (nhds 0) (nhds (threeStepWeightEval lam (W 0) (lam i))) := by
      simpa only [Function.comp_def] using
        (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt.tendsto.comp
          hW.continuousAt.tendsto
    exact hi.eventually (eventually_ne_nhds (hbaseRegular i))
  exact hpos.and hregular

theorem sixNodeActualPureNormalWeightPhase_zero_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    (∀ i, 0 < sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 i) ∧
      (∀ i, threeStepWeightEval lam
        (sixNodeActualPureNormalWeightPhase
          hlam hw hsum hfixed hcoprime u (n : ℕ) 0) (lam i) ≠ 0) := by
  have hbase := sixNodeActualPureNormalWeightPhase_zero_eq_even_or_odd
    hlam hw hsum hfixed hcoprime u n
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have heval₀ := sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    hlam hw hfixed
  have heval₁ := sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    hlam hw₁ hfixed₁
  rcases hbase with hb | hb
  · exact ⟨by simpa [hb] using hw, by simpa [hb] using heval₀⟩
  · exact ⟨by simpa [hb] using hw₁, by simpa [hb] using heval₁⟩

/-! ## Smooth phase coefficient curves -/

theorem contDiffAt_sixNodeActualPureNormalCubicPhase_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) (j : ℕ) :
    ContDiffAt ℝ ⊤
      (fun s ↦ (sixNodeActualPureNormalCubicPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) s).coeff j) 0 := by
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    simpa [W] using contDiffAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have houter := contDiffAt_sixNodeCanonicalCubic_coeff
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hbase.1) j
  change ContDiffAt ℝ ⊤
    ((fun v ↦ (sixNodeCanonicalCubic lam v).coeff j) ∘ W) 0
  exact houter.comp 0 hW

theorem contDiffAt_sixNodeActualPureNormalQuadraticPhase_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) (j : ℕ) :
    ContDiffAt ℝ ⊤
      (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) s).coeff j) 0 := by
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    simpa [W] using contDiffAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have houter :=
    contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
      hlam hbase.1 j
  change ContDiffAt ℝ ⊤
    ((fun v ↦ (sixNodeExplicitRecoveredQuadratic lam v).coeff j) ∘ W) 0
  exact houter.comp 0 hW

theorem contDiffAt_sixNodeActualPureNormalNormalPhase_coeff
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) (j : Fin 2) :
    ContDiffAt ℝ ⊤
      (fun s ↦ (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) s).coeff (j : ℕ)) 0 := by
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    simpa [W] using contDiffAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have houter :=
    contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
      hlam hbase.1 hbase.2 j
  change ContDiffAt ℝ ⊤
    ((fun v ↦
      (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) ∘ W) 0
  exact houter.comp 0 hW

theorem contDiffAt_sixNodeActualPureNormalEnergyPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    ContDiffAt ℝ ⊤
      (sixNodeActualPureNormalEnergyPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ)) 0 := by
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  have hW : ContDiffAt ℝ ⊤ W 0 := by
    simpa [W] using contDiffAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have houter := contDiffAt_threeStepWeightEnergy lam
    (sixNode_finiteMomentGram_three_det_ne_zero hlam hbase.1)
  change ContDiffAt ℝ ⊤
    ((fun v ↦ threeStepWeightEnergy lam v) ∘ W) 0
  exact houter.comp 0 hW

/-! ## First jets of the actual phase curves -/

theorem hasDerivAt_sixNodeActualPureNormalWeightPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    let W₀ := sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u
    let z := deriv W₀ 0
    HasDerivAt
      (sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ))
      (sixNodeCanonicalWeightTangentOrbit lam w z (n : ℕ)) 0 := by
  dsimp only
  let T := threeStepWeightMap lam
  let W₀ := sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u
  let z := deriv W₀ 0
  let W₁ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₀ s)
  let W₂ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₁ s)
  let W₃ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₂ s)
  have hW₀diff := contDiffAt_sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u
  have hW₀ : HasDerivAt W₀ z 0 := by
    exact (hW₀diff.differentiableAt (by simp)).hasDerivAt
  have hW₀zero : W₀ 0 = w := by simp [W₀]
  have hw₁ : ∀ i, 0 < T w i := by
    simpa [T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hT₀ : HasFDerivAt T (fderiv ℝ T w) w := by
    exact ((contDiffAt_threeStepWeightMap lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw)
      hHpos.ne').differentiableAt (by simp)).hasFDerivAt
  have hT₁ : HasFDerivAt T (fderiv ℝ T (T w)) (T w) := by
    exact ((contDiffAt_threeStepWeightMap lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁)
      hH₁pos.ne').differentiableAt (by simp)).hasFDerivAt
  have hW₁ : HasDerivAt W₁
      ((fderiv ℝ T w) z) 0 := by
    change HasDerivAt (T ∘ W₀) ((fderiv ℝ T w) z) 0
    have houter : HasFDerivAt T (fderiv ℝ T w) (W₀ 0) := by
      simpa [hW₀zero] using hT₀
    exact houter.comp_hasDerivAt 0 hW₀
  have hW₁zero : W₁ 0 = T w := by simp [W₁, hW₀zero]
  have hW₂ : HasDerivAt W₂
      ((fderiv ℝ T (T w)) ((fderiv ℝ T w) z)) 0 := by
    change HasDerivAt (T ∘ W₁) _ 0
    have houter : HasFDerivAt T (fderiv ℝ T (T w)) (W₁ 0) := by
      simpa [hW₁zero] using hT₁
    exact houter.comp_hasDerivAt 0 hW₁
  have hreturn : T (T w) = w := by
    simpa [T, threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
        hlam hw hfixed
  have hW₂zero : W₂ 0 = w := by
    simp [W₂, hW₁zero, hreturn]
  have hW₃ : HasDerivAt W₃
      ((fderiv ℝ T w)
        ((fderiv ℝ T (T w)) ((fderiv ℝ T w) z))) 0 := by
    change HasDerivAt (T ∘ W₂) _ 0
    have houter : HasFDerivAt T (fderiv ℝ T w) (W₂ 0) := by
      simpa [hW₂zero] using hT₀
    exact houter.comp_hasDerivAt 0 hW₂
  fin_cases n
  · change HasDerivAt W₀ z 0
    exact hW₀
  · change HasDerivAt W₁ ((fderiv ℝ T w) z) 0
    exact hW₁
  · change HasDerivAt W₂
      ((fderiv ℝ T (T w)) ((fderiv ℝ T w) z)) 0
    exact hW₂
  · rw [show sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u 3 = W₃ by rfl]
    simpa [z, T, sixNodeCanonicalWeightOrbit,
      sixNodeCanonicalWeightTangentOrbit, hreturn] using hW₃

theorem sixNodeActualPureNormalWeightPhase_zero_eq_orbit
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 =
      sixNodeCanonicalWeightOrbit lam w (n : ℕ) := by
  have hzero := sixNodeActualPureNormalWeightCurve_zero
    hlam hw hsum hfixed hcoprime u
  simp [sixNodeActualPureNormalWeightPhase, hzero]

theorem sixNodeActualPureNormalCubicPhase_zero_eq_orbit
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    sixNodeActualPureNormalCubicPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 =
      sixNodeCanonicalCubic lam
        (sixNodeCanonicalWeightOrbit lam w (n : ℕ)) := by
  unfold sixNodeActualPureNormalCubicPhase
  rw [sixNodeActualPureNormalWeightPhase_zero_eq_orbit
    hlam hw hsum hfixed hcoprime u n]

theorem sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 =
      sixNodeExplicitRecoveredQuadratic lam
        (sixNodeCanonicalWeightOrbit lam w (n : ℕ)) := by
  unfold sixNodeActualPureNormalQuadraticPhase
  rw [sixNodeActualPureNormalWeightPhase_zero_eq_orbit
    hlam hw hsum hfixed hcoprime u n]

theorem sixNodeActualPureNormalNormalPhase_zero_eq_orbit
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 =
      sixNodeExplicitFactorNormal lam
        (sixNodeCanonicalWeightOrbit lam w (n : ℕ)) := by
  unfold sixNodeActualPureNormalNormalPhase
  rw [sixNodeActualPureNormalWeightPhase_zero_eq_orbit
    hlam hw hsum hfixed hcoprime u n]

theorem sixNodeActualPureNormalEnergyPhase_zero_eq_orbit
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    sixNodeActualPureNormalEnergyPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ) 0 =
      threeStepWeightEnergy lam
        (sixNodeCanonicalWeightOrbit lam w (n : ℕ)) := by
  unfold sixNodeActualPureNormalEnergyPhase
  rw [sixNodeActualPureNormalWeightPhase_zero_eq_orbit
    hlam hw hsum hfixed hcoprime u n]

theorem sixNodeActualPureNormalCubicPhase_deriv_eval
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) (t : ℝ) :
    let z := deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0
    deriv (fun s ↦ (sixNodeActualPureNormalCubicPhase
      hlam hw hsum hfixed hcoprime u (n : ℕ) s).eval t) 0 =
      (sixNodeTangentOrbitCubicVariation
        lam w z (n : ℕ)).eval t := by
  dsimp only
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  let wₙ := sixNodeCanonicalWeightOrbit lam w (n : ℕ)
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  let zₙ := sixNodeCanonicalWeightTangentOrbit lam w z (n : ℕ)
  have hW : HasDerivAt W zₙ 0 := by
    simpa [W, z, zₙ] using hasDerivAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hWzero : W 0 = wₙ := by
    simpa [W, wₙ] using sixNodeActualPureNormalWeightPhase_zero_eq_orbit
      hlam hw hsum hfixed hcoprime u n
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have hdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) wₙ := by
    have hdet : (finiteMomentGram 3 lam wₙ).det ≠ 0 := by
      apply sixNode_finiteMomentGram_three_det_ne_zero hlam
      simpa [W, wₙ, hWzero] using hbase.1
    exact (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt
      (by simp)
  have hscalar := hasDerivAt_monicCubicFamily_eval_comp_curve
    hW hWzero (sixNodeCanonicalCubic_isMonicOfDegree lam) hdiff t
  simpa [W, wₙ, zₙ, sixNodeActualPureNormalCubicPhase,
    sixNodeTangentOrbitCubicVariation] using hscalar.deriv

theorem sixNodeActualPureNormalQuadraticPhase_deriv_eval
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) (t : ℝ) :
    let z := deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0
    deriv (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u (n : ℕ) s).eval t) 0 =
      (sixNodeTangentOrbitQuadraticVariation
        lam w z (n : ℕ)).eval t := by
  dsimp only
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  let wₙ := sixNodeCanonicalWeightOrbit lam w (n : ℕ)
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  let zₙ := sixNodeCanonicalWeightTangentOrbit lam w z (n : ℕ)
  have hW : HasDerivAt W zₙ 0 := by
    simpa [W, z, zₙ] using hasDerivAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hWzero : W 0 = wₙ := by
    simpa [W, wₙ] using sixNodeActualPureNormalWeightPhase_zero_eq_orbit
      hlam hw hsum hfixed hcoprime u n
  have hpr := eventually_sixNodeActualPureNormalWeightPhase_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have hmono : ∀ᶠ s in nhds (0 : ℝ), Polynomial.IsMonicOfDegree
      (sixNodeExplicitRecoveredQuadratic lam (W s)) 2 := by
    filter_upwards [hpr] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs.1
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have hdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeExplicitRecoveredQuadratic lam v).coeff (j : ℕ))
      wₙ := by
    apply ContDiffAt.differentiableAt
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff_of_positive
        hlam (by simpa [W, wₙ, hWzero] using hbase.1) j)
    simp
  have hscalar := hasDerivAt_monicQuadraticFamily_eval_comp_curve
    hW hWzero hmono hdiff t
  simpa [W, wₙ, zₙ, sixNodeActualPureNormalQuadraticPhase,
    sixNodeTangentOrbitQuadraticVariation] using hscalar.deriv

theorem sixNodeActualPureNormalNormalPhase_deriv_eval
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) (t : ℝ) :
    let z := deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0
    deriv (fun s ↦ (sixNodeActualPureNormalNormalPhase
      hlam hw hsum hfixed hcoprime u (n : ℕ) s).eval t) 0 =
      (sixNodeTangentOrbitNormalVariation
        lam w z (n : ℕ)).eval t := by
  dsimp only
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  let wₙ := sixNodeCanonicalWeightOrbit lam w (n : ℕ)
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  let zₙ := sixNodeCanonicalWeightTangentOrbit lam w z (n : ℕ)
  have hW : HasDerivAt W zₙ 0 := by
    simpa [W, z, zₙ] using hasDerivAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hWzero : W 0 = wₙ := by
    simpa [W, wₙ] using sixNodeActualPureNormalWeightPhase_zero_eq_orbit
      hlam hw hsum hfixed hcoprime u n
  have hpr := eventually_sixNodeActualPureNormalWeightPhase_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have haffine : ∀ᶠ s in nhds (0 : ℝ),
      (sixNodeExplicitFactorNormal lam (W s)).natDegree ≤ 1 := by
    filter_upwards [hpr] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs.1 hs.2
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have hdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) wₙ := by
    apply ContDiffAt.differentiableAt
      (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
        hlam (by simpa [W, wₙ, hWzero] using hbase.1)
        (by simpa [W, wₙ, hWzero] using hbase.2) j)
    simp
  have hscalar := hasDerivAt_affinePolynomialFamily_eval_comp_curve
    hW hWzero haffine hdiff t
  simpa [W, wₙ, zₙ, sixNodeActualPureNormalNormalPhase,
    sixNodeTangentOrbitNormalVariation] using hscalar.deriv

theorem sixNodeActualPureNormalEnergyPhase_deriv
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    let z := deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0
    deriv (sixNodeActualPureNormalEnergyPhase
      hlam hw hsum hfixed hcoprime u (n : ℕ)) 0 =
      sixNodeTangentOrbitEnergyVariation lam w z (n : ℕ) := by
  dsimp only
  let W := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n : ℕ)
  let wₙ := sixNodeCanonicalWeightOrbit lam w (n : ℕ)
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  let zₙ := sixNodeCanonicalWeightTangentOrbit lam w z (n : ℕ)
  have hW : HasDerivAt W zₙ 0 := by
    simpa [W, z, zₙ] using hasDerivAt_sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n
  have hWzero : W 0 = wₙ := by
    simpa [W, wₙ] using sixNodeActualPureNormalWeightPhase_zero_eq_orbit
      hlam hw hsum hfixed hcoprime u n
  have hbase := sixNodeActualPureNormalWeightPhase_zero_positive_regular
    hlam hw hsum hfixed hcoprime u n
  have houter : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) wₙ := by
    apply ContDiffAt.differentiableAt
      (contDiffAt_threeStepWeightEnergy lam
        (sixNode_finiteMomentGram_three_det_ne_zero hlam
          (by simpa [W, wₙ, hWzero] using hbase.1)))
    simp
  have hscalar := houter.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hW hWzero.symm
  change deriv ((fun v ↦ threeStepWeightEnergy lam v) ∘ W) 0 =
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) wₙ) zₙ
  exact hscalar.deriv

/-! ## The exact phase-zero first and second jets -/

theorem eventually_sixNodeActualPureNormal_phaseZero_coordinates
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {u : Polynomial ℝ} (hu : u.natDegree ≤ 1) :
    ∀ᶠ s in nhds (0 : ℝ),
      sixNodeActualPureNormalEnergyPhase
          hlam hw hsum hfixed hcoprime u 0 s =
          threeStepWeightEnergy lam w ∧
      sixNodeActualPureNormalQuadraticPhase
          hlam hw hsum hfixed hcoprime u 0 s =
          sixNodeExplicitRecoveredQuadratic lam w ∧
      sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime u 0 s = Polynomial.C s * u := by
  have hcoords := eventually_sixNodeActualPureNormalWeightCurve_coordinates
    hlam hw hsum hfixed hcoprime u
  have hpr := eventually_sixNodeActualPureNormalWeightPhase_positive_regular
    hlam hw hsum hfixed hcoprime u (0 : Fin 4)
  obtain ⟨_hHnext, _hKnext, hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive hlam hw
  filter_upwards [hcoords, hpr] with s hx hs
  have hH := congrArg
    (fun c : SixNodeFactorCoordinateSpace ↦ c.1) hx
  have hKc := congrArg
    (fun c : SixNodeFactorCoordinateSpace ↦ c.2.1) hx
  have hUc := congrArg
    (fun c : SixNodeFactorCoordinateSpace ↦ c.2.2) hx
  have henergy : sixNodeActualPureNormalEnergyPhase
      hlam hw hsum hfixed hcoprime u 0 s =
        threeStepWeightEnergy lam w := by
    simpa [sixNodeActualPureNormalEnergyPhase,
      sixNodeActualPureNormalWeightPhase, sixNodeCanonicalWeightOrbit,
      sixNodeCoordinateLine, sixNodePureNormalCoordinateDirection,
      sixNodeExplicitFactorCoordinates] using hH
  have hquad : sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u 0 s =
        sixNodeExplicitRecoveredQuadratic lam w := by
    have hKs := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs.1
    have hKs' : Polynomial.IsMonicOfDegree
        (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeActualPureNormalWeightCurve
            hlam hw hsum hfixed hcoprime u s)) 2 := by
      simpa [sixNodeActualPureNormalWeightPhase,
        sixNodeCanonicalWeightOrbit] using hKs
    apply Polynomial.funext
    intro t
    change (sixNodeExplicitRecoveredQuadratic lam
      (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u s)).eval t =
      (sixNodeExplicitRecoveredQuadratic lam w).eval t
    rw [monicQuadratic_eval_eq_coefficients hKs',
      monicQuadratic_eval_eq_coefficients hKbase]
    have h0 := congrArg (fun c : Fin 2 → ℝ ↦ c 0) hKc
    have h1 := congrArg (fun c : Fin 2 → ℝ ↦ c 1) hKc
    simp [sixNodeCoordinateLine, sixNodePureNormalCoordinateDirection,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitRecoveredQuadraticCoefficients] at h0 h1
    rw [h0, h1]
  have hnormal : sixNodeActualPureNormalNormalPhase
      hlam hw hsum hfixed hcoprime u 0 s = Polynomial.C s * u := by
    have hUs := sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs.1 hs.2
    have hUs' : (sixNodeExplicitFactorNormal lam
        (sixNodeActualPureNormalWeightCurve
          hlam hw hsum hfixed hcoprime u s)).natDegree ≤ 1 := by
      simpa [sixNodeActualPureNormalWeightPhase,
        sixNodeCanonicalWeightOrbit] using hUs
    apply Polynomial.funext
    intro t
    change (sixNodeExplicitFactorNormal lam
      (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u s)).eval t =
      (Polynomial.C s * u).eval t
    rw [affinePolynomial_eval_eq_coefficients hUs']
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [affinePolynomial_eval_eq_coefficients hu]
    have h0 := congrArg (fun c : Fin 2 → ℝ ↦ c 0) hUc
    have h1 := congrArg (fun c : Fin 2 → ℝ ↦ c 1) hUc
    simp [sixNodeCoordinateLine, sixNodePureNormalCoordinateDirection,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hUbase] at h0 h1
    change
      (sixNodeExplicitFactorNormal lam
        (sixNodeActualPureNormalWeightCurve
          hlam hw hsum hfixed hcoprime u s)).coeff 1 * t +
        (sixNodeExplicitFactorNormal lam
          (sixNodeActualPureNormalWeightCurve
            hlam hw hsum hfixed hcoprime u s)).coeff 0 =
      s * (u.coeff 1 * t + u.coeff 0)
    rw [h0, h1]
    ring
  exact ⟨henergy, hquad, hnormal⟩

theorem sixNodeActualPureNormal_phaseZero_firstJets
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {u : Polynomial ℝ} (hu : u.natDegree ≤ 1) :
    let z := deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0
    sixNodeTangentOrbitEnergyVariation lam w z 0 = 0 ∧
      sixNodeTangentOrbitQuadraticVariation lam w z 0 = 0 ∧
      sixNodeTangentOrbitNormalVariation lam w z 0 = u := by
  dsimp only
  have hcoord := eventually_sixNodeActualPureNormal_phaseZero_coordinates
    hlam hw hsum hfixed hcoprime hu
  have hEeq : sixNodeActualPureNormalEnergyPhase
      hlam hw hsum hfixed hcoprime u 0 =ᶠ[nhds 0]
        (fun _ : ℝ ↦ threeStepWeightEnergy lam w) :=
    hcoord.mono fun s hs ↦ hs.1
  have hKeq : sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u 0 =ᶠ[nhds 0]
        (fun _ : ℝ ↦ sixNodeExplicitRecoveredQuadratic lam w) :=
    hcoord.mono fun s hs ↦ hs.2.1
  have hUeq : sixNodeActualPureNormalNormalPhase
      hlam hw hsum hfixed hcoprime u 0 =ᶠ[nhds 0]
        (fun s : ℝ ↦ Polynomial.C s * u) :=
    hcoord.mono fun s hs ↦ hs.2.2
  have henergy : sixNodeTangentOrbitEnergyVariation lam w
      (deriv (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u) 0) 0 = 0 := by
    calc
      _ = deriv (sixNodeActualPureNormalEnergyPhase
          hlam hw hsum hfixed hcoprime u 0) 0 := by
        symm
        simpa using sixNodeActualPureNormalEnergyPhase_deriv
          hlam hw hsum hfixed hcoprime u (0 : Fin 4)
      _ = deriv (fun _ : ℝ ↦ threeStepWeightEnergy lam w) 0 :=
        hEeq.deriv_eq
      _ = 0 := by simp
  have hquad : sixNodeTangentOrbitQuadraticVariation lam w
      (deriv (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u) 0) 0 = 0 := by
    apply Polynomial.funext
    intro t
    have heval : (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 0 s).eval t) =ᶠ[nhds 0]
        (fun _ : ℝ ↦ (sixNodeExplicitRecoveredQuadratic lam w).eval t) :=
      hKeq.fun_comp (fun K : Polynomial ℝ ↦ K.eval t)
    calc
      _ = deriv (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
          hlam hw hsum hfixed hcoprime u 0 s).eval t) 0 := by
        symm
        simpa using sixNodeActualPureNormalQuadraticPhase_deriv_eval
          hlam hw hsum hfixed hcoprime u (0 : Fin 4) t
      _ = deriv (fun _ : ℝ ↦
          (sixNodeExplicitRecoveredQuadratic lam w).eval t) 0 :=
        heval.deriv_eq
      _ = 0 := by simp
      _ = (0 : Polynomial ℝ).eval t := by simp
  have hnormal : sixNodeTangentOrbitNormalVariation lam w
      (deriv (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u) 0) 0 = u := by
    apply Polynomial.funext
    intro t
    have heval : (fun s ↦ (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime u 0 s).eval t) =ᶠ[nhds 0]
        (fun s : ℝ ↦ s * u.eval t) := by
      filter_upwards [hUeq] with s hs
      rw [hs]
      simp
    calc
      _ = deriv (fun s ↦ (sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime u 0 s).eval t) 0 := by
        symm
        simpa using sixNodeActualPureNormalNormalPhase_deriv_eval
          hlam hw hsum hfixed hcoprime u (0 : Fin 4) t
      _ = deriv (fun s : ℝ ↦ s * u.eval t) 0 := heval.deriv_eq
      _ = u.eval t := by simp
  exact ⟨henergy, hquad, hnormal⟩

theorem sixNodeActualPureNormal_phaseZero_halfJets
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {u : Polynomial ℝ} (hu : u.natDegree ≤ 1) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2
        (sixNodeActualPureNormalEnergyPhase
          hlam hw hsum hfixed hcoprime u 0) 0 = 0 ∧
      sixNodeQuadraticHalfSecondJet
        (sixNodeActualPureNormalQuadraticPhase
          hlam hw hsum hfixed hcoprime u 0) = 0 ∧
      sixNodeAffineHalfSecondJet
        (sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime u 0) = 0 := by
  have hcoord := eventually_sixNodeActualPureNormal_phaseZero_coordinates
    hlam hw hsum hfixed hcoprime hu
  have hEeq : sixNodeActualPureNormalEnergyPhase
      hlam hw hsum hfixed hcoprime u 0 =ᶠ[nhds 0]
        (fun _ : ℝ ↦ threeStepWeightEnergy lam w) :=
    hcoord.mono fun s hs ↦ hs.1
  have hKeq : sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u 0 =ᶠ[nhds 0]
        (fun _ : ℝ ↦ sixNodeExplicitRecoveredQuadratic lam w) :=
    hcoord.mono fun s hs ↦ hs.2.1
  have hUeq : sixNodeActualPureNormalNormalPhase
      hlam hw hsum hfixed hcoprime u 0 =ᶠ[nhds 0]
        (fun s : ℝ ↦ Polynomial.C s * u) :=
    hcoord.mono fun s hs ↦ hs.2.2
  have henergy : (2 : ℝ)⁻¹ * iteratedDeriv 2
      (sixNodeActualPureNormalEnergyPhase
        hlam hw hsum hfixed hcoprime u 0) 0 = 0 := by
    rw [hEeq.iteratedDeriv_eq 2]
    simp [iteratedDeriv_const]
  have hk (j : ℕ) : iteratedDeriv 2
      (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 0 s).coeff j) 0 = 0 := by
    have heq : (fun s ↦ (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 0 s).coeff j) =ᶠ[nhds 0]
        (fun _ : ℝ ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff j) :=
      hKeq.fun_comp (fun K : Polynomial ℝ ↦ K.coeff j)
    rw [heq.iteratedDeriv_eq 2]
    simp [iteratedDeriv_const]
  have hucoeff (j : ℕ) : iteratedDeriv 2
      (fun s ↦ (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime u 0 s).coeff j) 0 = 0 := by
    have heq : (fun s ↦ (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime u 0 s).coeff j) =ᶠ[nhds 0]
        (fun s : ℝ ↦ s * u.coeff j) := by
      filter_upwards [hUeq] with s hs
      rw [hs]
      simp
    rw [heq.iteratedDeriv_eq 2]
    rw [show (fun s : ℝ ↦ s * u.coeff j) =
        fun s : ℝ ↦ s • u.coeff j by funext s; simp]
    rw [iteratedDeriv_smul_const (n := 2) contDiffAt_id]
    change iteratedDeriv 2 id 0 • u.coeff j = 0
    rw [iteratedDeriv_id]
    simp
  have hquad : sixNodeQuadraticHalfSecondJet
      (sixNodeActualPureNormalQuadraticPhase
        hlam hw hsum hfixed hcoprime u 0) = 0 := by
    simp [sixNodeQuadraticHalfSecondJet, hk]
  have hnormal : sixNodeAffineHalfSecondJet
      (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime u 0) = 0 := by
    simp [sixNodeAffineHalfSecondJet, hucoeff]
  exact ⟨henergy, hquad, hnormal⟩

theorem sixNodeActualPureNormalWeightCurve_sum
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (s : ℝ) :
    ∑ i : Fin 6, sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u s i = 1 := by
  unfold sixNodeActualPureNormalWeightCurve sixNodeActualCoordinateWeight
    sixNodeTangentWeight
  rw [Finset.sum_add_distrib, hsum]
  have hz := (sixNodeActualFactorCoordinateLocalInverse
    hlam hw hsum hfixed hcoprime
      (sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection u) s)).property
  change ∑ i : Fin 6,
    (sixNodeActualFactorCoordinateLocalInverse
      hlam hw hsum hfixed hcoprime
        (sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
          (sixNodePureNormalCoordinateDirection u) s)).1 i = 0 at hz
  rw [hz, add_zero]

theorem sixNodeActualPureNormalWeightCurve_deriv_sum_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) :
    ∑ i : Fin 6, deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0 i = 0 := by
  let W := sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u
  have hWdiff := contDiffAt_sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u
  have hW : HasDerivAt W (deriv W 0) 0 :=
    (hWdiff.differentiableAt (by simp)).hasDerivAt
  let L : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin 6, ContinuousLinearMap.proj i
  have hsumDeriv : HasDerivAt (fun s ↦ L (W s)) (L (deriv W 0)) 0 := by
    change HasDerivAt (L ∘ W) (L (deriv W 0)) 0
    exact L.hasFDerivAt.comp_hasDerivAt 0 hW
  have hconst : (fun s ↦ L (W s)) = fun _ : ℝ ↦ 1 := by
    funext s
    simpa [L] using sixNodeActualPureNormalWeightCurve_sum
      hlam hw hsum hfixed hcoprime u s
  rw [hconst] at hsumDeriv
  have hzero : L (deriv W 0) = 0 := by
    simpa using hsumDeriv.deriv.symm
  simpa [L, W] using hzero

/-! ## Actual twice-differentiated factor identities -/

theorem sixNodeActualPureNormal_factor_halfSecond_identity
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : ℕ) (hn : n + 1 < 4)
    (hEnergyFirst :
      let z := deriv (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u) 0
      sixNodeTangentOrbitEnergyVariation lam w z (n + 1) = 0) :
    let Kc := sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u n
    let A := sixNodeActualPureNormalCubicPhase
      hlam hw hsum hfixed hcoprime u n
    let B := sixNodeActualPureNormalCubicPhase
      hlam hw hsum hfixed hcoprime u (n + 1)
    let U := sixNodeActualPureNormalNormalPhase
      hlam hw hsum hfixed hcoprime u n
    let Kn := sixNodeActualPureNormalQuadraticPhase
      hlam hw hsum hfixed hcoprime u (n + 1)
    let H := sixNodeActualPureNormalEnergyPhase
      hlam hw hsum hfixed hcoprime u (n + 1)
    let z := deriv (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u) 0
    sixNodeQuadraticHalfSecondJet Kc * A 0 * B 0 +
        Kc 0 * sixNodeCubicHalfSecondJet A * B 0 +
        Kc 0 * A 0 * sixNodeCubicHalfSecondJet B +
        sixNodeTangentOrbitQuadraticVariation lam w z n *
          sixNodeTangentOrbitCubicVariation lam w z n * B 0 +
        sixNodeTangentOrbitQuadraticVariation lam w z n * A 0 *
          sixNodeTangentOrbitCubicVariation lam w z (n + 1) +
        Kc 0 * sixNodeTangentOrbitCubicVariation lam w z n *
          sixNodeTangentOrbitCubicVariation lam w z (n + 1) =
      sixNodeNodalPolynomial lam *
          (sixNodeQuadraticHalfSecondJet Kc +
            sixNodeAffineHalfSecondJet U) +
        Polynomial.C ((2 : ℝ)⁻¹ * iteratedDeriv 2 H 0) * Kc 0 +
        Polynomial.C (H 0) * sixNodeQuadraticHalfSecondJet Kn := by
  dsimp only
  let ni : Fin 4 := ⟨n, by omega⟩
  let mi : Fin 4 := ⟨n + 1, hn⟩
  let Wn := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u n
  let Wm := sixNodeActualPureNormalWeightPhase
    hlam hw hsum hfixed hcoprime u (n + 1)
  let Kc := sixNodeActualPureNormalQuadraticPhase
    hlam hw hsum hfixed hcoprime u n
  let A := sixNodeActualPureNormalCubicPhase
    hlam hw hsum hfixed hcoprime u n
  let B := sixNodeActualPureNormalCubicPhase
    hlam hw hsum hfixed hcoprime u (n + 1)
  let U := sixNodeActualPureNormalNormalPhase
    hlam hw hsum hfixed hcoprime u n
  let Kn := sixNodeActualPureNormalQuadraticPhase
    hlam hw hsum hfixed hcoprime u (n + 1)
  let H := sixNodeActualPureNormalEnergyPhase
    hlam hw hsum hfixed hcoprime u (n + 1)
  let z := deriv (sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u) 0
  have hprn := eventually_sixNodeActualPureNormalWeightPhase_positive_regular
    hlam hw hsum hfixed hcoprime u ni
  have hprm := eventually_sixNodeActualPureNormalWeightPhase_positive_regular
    hlam hw hsum hfixed hcoprime u mi
  have hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Kc s) 2 := by
    filter_upwards [hprn] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs.1
  have hAmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam (Wn s)
  have hBmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (B s) 3 :=
    Filter.Eventually.of_forall fun s ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam (Wm s)
  have hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1 := by
    filter_upwards [hprn] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs.1 hs.2
  have hKnmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Kn s) 2 := by
    filter_upwards [hprm] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hs.1
  have hKdiff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (Kc s).coeff (j : ℕ)) 0 :=
    (contDiffAt_sixNodeActualPureNormalQuadraticPhase_coeff
      hlam hw hsum hfixed hcoprime u ni j).of_le (by simp)
  have hAdiff (j : Fin 3) : ContDiffAt ℝ 2
      (fun s ↦ (A s).coeff (j : ℕ)) 0 :=
    (contDiffAt_sixNodeActualPureNormalCubicPhase_coeff
      hlam hw hsum hfixed hcoprime u ni j).of_le (by simp)
  have hBdiff (j : Fin 3) : ContDiffAt ℝ 2
      (fun s ↦ (B s).coeff (j : ℕ)) 0 :=
    (contDiffAt_sixNodeActualPureNormalCubicPhase_coeff
      hlam hw hsum hfixed hcoprime u mi j).of_le (by simp)
  have hUdiff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U s).coeff (j : ℕ)) 0 :=
    (contDiffAt_sixNodeActualPureNormalNormalPhase_coeff
      hlam hw hsum hfixed hcoprime u ni j).of_le (by simp)
  have hKndiff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (Kn s).coeff (j : ℕ)) 0 :=
    (contDiffAt_sixNodeActualPureNormalQuadraticPhase_coeff
      hlam hw hsum hfixed hcoprime u mi j).of_le (by simp)
  have hHdiff : ContDiffAt ℝ 2 H 0 :=
    (contDiffAt_sixNodeActualPureNormalEnergyPhase
      hlam hw hsum hfixed hcoprime u mi).of_le (by simp)
  obtain ⟨_hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hreturn : threeStepWeightMap lam (threeStepWeightMap lam w) = w := by
    simpa [threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
        hlam hw hfixed
  have hKnzero : Kn 0 = Kc 0 := by
    rw [show Kn 0 = sixNodeExplicitRecoveredQuadratic lam
        (sixNodeCanonicalWeightOrbit lam w (n + 1)) by
      simpa [Kn, mi] using
        sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
          hlam hw hsum hfixed hcoprime u mi]
    rw [show Kc 0 = sixNodeExplicitRecoveredQuadratic lam
        (sixNodeCanonicalWeightOrbit lam w n) by
      simpa [Kc, ni] using
        sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
          hlam hw hsum hfixed hcoprime u ni]
    have hnle : n ≤ 2 := by omega
    interval_cases n <;>
      simp [sixNodeCanonicalWeightOrbit, hreturn, hKnext]
  have hKfirst (t : ℝ) : deriv (fun s ↦ (Kc s).eval t) 0 =
      (sixNodeTangentOrbitQuadraticVariation lam w z n).eval t := by
    simpa [Kc, z, ni] using
      sixNodeActualPureNormalQuadraticPhase_deriv_eval
        hlam hw hsum hfixed hcoprime u ni t
  have hAfirst (t : ℝ) : deriv (fun s ↦ (A s).eval t) 0 =
      (sixNodeTangentOrbitCubicVariation lam w z n).eval t := by
    simpa [A, z, ni] using
      sixNodeActualPureNormalCubicPhase_deriv_eval
        hlam hw hsum hfixed hcoprime u ni t
  have hBfirst (t : ℝ) : deriv (fun s ↦ (B s).eval t) 0 =
      (sixNodeTangentOrbitCubicVariation lam w z (n + 1)).eval t := by
    simpa [B, z, mi] using
      sixNodeActualPureNormalCubicPhase_deriv_eval
        hlam hw hsum hfixed hcoprime u mi t
  have hHfirst : deriv H 0 = 0 := by
    rw [sixNodeActualPureNormalEnergyPhase_deriv
      hlam hw hsum hfixed hcoprime u mi]
    simpa [z, mi] using hEnergyFirst
  have hfactor : ∀ᶠ s in nhds (0 : ℝ),
      Kc s * A s * B s =
        sixNodeNodalPolynomial lam * (Kc s + U s) +
          Polynomial.C (H s) * Kn s := by
    filter_upwards [hprn] with s hs
    simpa [Kc, A, B, U, Kn, H, Wn, Wm,
      sixNodeActualPureNormalQuadraticPhase,
      sixNodeActualPureNormalCubicPhase,
      sixNodeActualPureNormalNormalPhase,
      sixNodeActualPureNormalEnergyPhase,
      sixNodeActualPureNormalWeightPhase,
      sixNodeCanonicalWeightOrbit] using
        sixNode_explicit_factor_identity_of_positive_regular
          hlam hs.1 hs.2
  exact sixNode_factor_halfSecond_identity
    hKmono hAmono hBmono hUaffine hKnmono
    hKdiff hAdiff hBdiff hUdiff hKndiff hHdiff
    rfl rfl rfl hKnzero rfl hKfirst hAfirst hBfirst hHfirst hfactor

/-! ## Identifying the phase-two jet with the actual Hessian -/

theorem sixNodeActualRootCurvatureB_eval_eq_halfNormalPhase_two
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {u : Polynomial ℝ} (hu : u.natDegree ≤ 1) (t : ℝ) :
    (sixNodeActualRootCurvatureB
      hlam hw hsum hfixed hcoprime u u).eval t =
      (sixNodeAffineHalfSecondJet
        (sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime u 2)).eval t := by
  let F := sixNodeActualFactorNormalIncrement
    hlam hw hsum hfixed hcoprime
  let a := sixNodeExplicitFactorCoordinates lam w
  let v := sixNodePureNormalCoordinateDirection u
  let line := sixNodeCoordinateLine a v
  let U₀ := sixNodeActualPureNormalNormalPhase
    hlam hw hsum hfixed hcoprime u 0
  let U₂ := sixNodeActualPureNormalNormalPhase
    hlam hw hsum hfixed hcoprime u 2
  have hF : ContDiffAt ℝ 2 F a := by
    simpa [F, a] using
      (contDiffAt_sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime).of_le (by norm_num)
  have hcoordLine : ContDiffAt ℝ 2 line 0 := by
    simpa [line] using contDiffAt_sixNodeCoordinateLine_two a v
  have hFlineZero : ContDiffAt ℝ 2 F (line 0) := by
    simpa [line, sixNodeCoordinateLine] using hF
  have hline : ContDiffAt ℝ 2 (fun s ↦ F (line s)) 0 := by
    exact hFlineZero.comp 0 hcoordLine
  have hhess :
      (fderiv ℝ (fderiv ℝ F) a) v v =
        iteratedDeriv 2 (fun s ↦ F (line s)) 0 := by
    simpa [line] using
      fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine hF
  have hmap := iteratedDeriv_continuousLinearMap_comp_two
    (sixNodeAffineCoefficientEval t) hline
  have hpr₀ :=
    eventually_sixNodeActualPureNormalWeightPhase_positive_regular
      hlam hw hsum hfixed hcoprime u (0 : Fin 4)
  have hpr₂ :=
    eventually_sixNodeActualPureNormalWeightPhase_positive_regular
      hlam hw hsum hfixed hcoprime u (2 : Fin 4)
  have hU₀aff : ∀ᶠ s in nhds (0 : ℝ), (U₀ s).natDegree ≤ 1 := by
    filter_upwards [hpr₀] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs.1 hs.2
  have hU₂aff : ∀ᶠ s in nhds (0 : ℝ), (U₂ s).natDegree ≤ 1 := by
    filter_upwards [hpr₂] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hs.1 hs.2
  have hU₀coeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U₀ s).coeff (j : ℕ)) 0 := by
    simpa [U₀] using
      (contDiffAt_sixNodeActualPureNormalNormalPhase_coeff
        hlam hw hsum hfixed hcoprime u (0 : Fin 4) j).of_le (by norm_num)
  have hU₂coeff (j : Fin 2) : ContDiffAt ℝ 2
      (fun s ↦ (U₂ s).coeff (j : ℕ)) 0 := by
    simpa [U₂] using
      (contDiffAt_sixNodeActualPureNormalNormalPhase_coeff
        hlam hw hsum hfixed hcoprime u (2 : Fin 4) j).of_le (by norm_num)
  have hU₀eval : ContDiffAt ℝ 2 (fun s ↦ (U₀ s).eval t) 0 :=
    contDiffAt_affinePolynomialCurve_eval hU₀aff hU₀coeff t
  have hU₂eval : ContDiffAt ℝ 2 (fun s ↦ (U₂ s).eval t) 0 :=
    contDiffAt_affinePolynomialCurve_eval hU₂aff hU₂coeff t
  have hlineTendsto : Tendsto line (nhds 0) (nhds a) := by
    convert (hasDerivAt_sixNodeCoordinateLine a v).continuousAt.tendsto using 1 <;>
      simp [line, sixNodeCoordinateLine]
  have hactual := hlineTendsto.eventually
    (eventually_sixNodeActualFactorNormalIncrement_eq_actual
      hlam hw hsum hfixed hcoprime)
  have hpath :
      (fun s ↦ sixNodeAffineCoefficientEval t (F (line s))) =ᶠ[nhds 0]
        (fun s ↦ (U₂ s).eval t - (U₀ s).eval t) := by
    filter_upwards [hactual, hU₀aff, hU₂aff] with s hs hs₀ hs₂
    rw [show F (line s) =
        sixNodeExplicitFactorNormalCoefficients lam
            (threeStepWeightReturn lam
              (sixNodeActualCoordinateWeight
                hlam hw hsum hfixed hcoprime (line s))) -
          sixNodeExplicitFactorNormalCoefficients lam
            (sixNodeActualCoordinateWeight
              hlam hw hsum hfixed hcoprime (line s)) by
      simpa [F] using hs]
    simp only [sixNodeAffineCoefficientEval_apply, Pi.sub_apply,
      sixNodeExplicitFactorNormalCoefficients]
    rw [affinePolynomial_eval_eq_coefficients hs₀,
      affinePolynomial_eval_eq_coefficients hs₂]
    simp [F, line, a, v, U₀, U₂,
      sixNodeActualPureNormalNormalPhase,
      sixNodeActualPureNormalWeightPhase,
      sixNodeActualPureNormalWeightCurve,
      sixNodeCanonicalWeightOrbit, threeStepWeightReturn]
    ring
  rw [sixNodeActualRootCurvatureB_eval]
  change (2 : ℝ)⁻¹ *
      sixNodeAffineCoefficientEval t
        ((fderiv ℝ (fderiv ℝ F) a) v v) = _
  rw [hhess, ← hmap, hpath.iteratedDeriv_eq 2]
  rw [show (fun s ↦ (U₂ s).eval t - (U₀ s).eval t) =
      (fun s ↦ (U₂ s).eval t) - (fun s ↦ (U₀ s).eval t) by rfl,
    iteratedDeriv_sub hU₂eval hU₀eval]
  have hjet₀ := sixNodeAffineHalfSecondJet_eval hU₀aff hU₀coeff t
  have hjet₂ := sixNodeAffineHalfSecondJet_eval hU₂aff hU₂coeff t
  have hzero := sixNodeActualPureNormal_phaseZero_halfJets
    hlam hw hsum hfixed hcoprime hu
  have hU₀zero : sixNodeAffineHalfSecondJet U₀ = 0 := by
    simpa [U₀] using hzero.2.2
  calc
    (2 : ℝ)⁻¹ *
        (iteratedDeriv 2 (fun s ↦ (U₂ s).eval t) 0 -
          iteratedDeriv 2 (fun s ↦ (U₀ s).eval t) 0) =
        (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ (U₂ s).eval t) 0 -
          (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ (U₀ s).eval t) 0 := by
      ring
    _ = (sixNodeAffineHalfSecondJet U₂).eval t -
        (sixNodeAffineHalfSecondJet U₀).eval t := by
      rw [hjet₂, hjet₀]
    _ = (sixNodeAffineHalfSecondJet
        (sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime u 2)).eval t := by
      rw [hU₀zero]
      simp [U₂]

/-! ## The first root evaluation -/

theorem sixNodeActualPureNormal_halfNormalPhase_two_eval_first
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
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : (sixNodeCanonicalCubic lam w).eval rho ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho ≠ 0)
    (hDsigma : (sixNodeNodalPolynomial lam).eval sigma ≠ 0) :
    (sixNodeAffineHalfSecondJet
      (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime
          (Polynomial.X - Polynomial.C rho) 2)).eval rho =
      sixNodeFirstRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  let D := sixNodeNodalPolynomial lam
  let C := threeStepWeightEnergy lam w
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let u := Polynomial.X - Polynomial.C rho
  let J := sixNodeDividedDifference D sigma
  let d := -D.eval sigma / C
  let W₀ := sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u
  let z := deriv W₀ 0
  let p := sixNodeTangentOrbitCubicVariation lam w z 0
  let q := sixNodeTangentOrbitCubicVariation lam w z 1
  let k₀ := sixNodeTangentOrbitQuadraticVariation lam w z 0
  let k₁ := sixNodeTangentOrbitQuadraticVariation lam w z 1
  let k₂ := sixNodeTangentOrbitQuadraticVariation lam w z 2
  let A₀ := sixNodeActualPureNormalCubicPhase
    hlam hw hsum hfixed hcoprime u 0
  let A₁ := sixNodeActualPureNormalCubicPhase
    hlam hw hsum hfixed hcoprime u 1
  let A₂ := sixNodeActualPureNormalCubicPhase
    hlam hw hsum hfixed hcoprime u 2
  let A₃ := sixNodeActualPureNormalCubicPhase
    hlam hw hsum hfixed hcoprime u 3
  let L₀ := sixNodeActualPureNormalQuadraticPhase
    hlam hw hsum hfixed hcoprime u 0
  let L₁ := sixNodeActualPureNormalQuadraticPhase
    hlam hw hsum hfixed hcoprime u 1
  let L₂ := sixNodeActualPureNormalQuadraticPhase
    hlam hw hsum hfixed hcoprime u 2
  let L₃ := sixNodeActualPureNormalQuadraticPhase
    hlam hw hsum hfixed hcoprime u 3
  let U₀ := sixNodeActualPureNormalNormalPhase
    hlam hw hsum hfixed hcoprime u 0
  let U₁ := sixNodeActualPureNormalNormalPhase
    hlam hw hsum hfixed hcoprime u 1
  let U₂ := sixNodeActualPureNormalNormalPhase
    hlam hw hsum hfixed hcoprime u 2
  let H₁ := sixNodeActualPureNormalEnergyPhase
    hlam hw hsum hfixed hcoprime u 1
  let H₂ := sixNodeActualPureNormalEnergyPhase
    hlam hw hsum hfixed hcoprime u 2
  let H₃ := sixNodeActualPureNormalEnergyPhase
    hlam hw hsum hfixed hcoprime u 3
  let x₀ := sixNodeCubicHalfSecondJet A₀
  let x₁ := sixNodeCubicHalfSecondJet A₁
  let x₂ := sixNodeCubicHalfSecondJet A₂
  let x₃ := sixNodeCubicHalfSecondJet A₃
  let ell₀ := sixNodeQuadraticHalfSecondJet L₀
  let ell₁ := sixNodeQuadraticHalfSecondJet L₁
  let ell₂ := sixNodeQuadraticHalfSecondJet L₂
  let ell₃ := sixNodeQuadraticHalfSecondJet L₃
  let a₀ := sixNodeAffineHalfSecondJet U₀
  let a₁ := sixNodeAffineHalfSecondJet U₁
  let a₂ := sixNodeAffineHalfSecondJet U₂
  let eta₁ := (2 : ℝ)⁻¹ * iteratedDeriv 2 H₁ 0
  let eta₂ := (2 : ℝ)⁻¹ * iteratedDeriv 2 H₂ 0
  let eta₃ := (2 : ℝ)⁻¹ * iteratedDeriv 2 H₃ 0
  have hu : u.natDegree ≤ 1 := by
    simpa [u] using Polynomial.natDegree_X_sub_C_le rho
  have hCpos : 0 < C := by
    simpa [C] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hCne : C ≠ 0 := hCpos.ne'
  have hd : d ≠ 0 := by
    dsimp [d]
    exact div_ne_zero (neg_ne_zero.mpr hDsigma) hCne
  have hreturn : threeStepWeightMap lam (threeStepWeightMap lam w) = w := by
    simpa [threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet hlam hw hfixed
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hbaseA₀ : A₀ 0 = P := by
    simpa [A₀, P] using sixNodeActualPureNormalCubicPhase_zero_eq_orbit
      hlam hw hsum hfixed hcoprime u (0 : Fin 4)
  have hbaseA₁ : A₁ 0 = Q := by
    simpa [A₁, Q, sixNodeCanonicalWeightOrbit] using
      sixNodeActualPureNormalCubicPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (1 : Fin 4)
  have hbaseA₂ : A₂ 0 = P := by
    simpa [A₂, P, sixNodeCanonicalWeightOrbit, hreturn] using
      sixNodeActualPureNormalCubicPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (2 : Fin 4)
  have hbaseA₃ : A₃ 0 = Q := by
    simpa [A₃, Q, sixNodeCanonicalWeightOrbit, hreturn] using
      sixNodeActualPureNormalCubicPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (3 : Fin 4)
  have hbaseL₀ : L₀ 0 = K := by
    simpa [L₀, K] using sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
      hlam hw hsum hfixed hcoprime u (0 : Fin 4)
  have hbaseL₁ : L₁ 0 = K := by
    simpa [L₁, K, sixNodeCanonicalWeightOrbit, hKnext] using
      sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (1 : Fin 4)
  have hbaseL₂ : L₂ 0 = K := by
    simpa [L₂, K, sixNodeCanonicalWeightOrbit, hreturn] using
      sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (2 : Fin 4)
  have hbaseL₃ : L₃ 0 = K := by
    simpa [L₃, K, sixNodeCanonicalWeightOrbit, hreturn, hKnext] using
      sixNodeActualPureNormalQuadraticPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (3 : Fin 4)
  have hbaseH₁ : H₁ 0 = C := by
    simpa [H₁, C, sixNodeCanonicalWeightOrbit, hHnext] using
      sixNodeActualPureNormalEnergyPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (1 : Fin 4)
  have hbaseH₂ : H₂ 0 = C := by
    simpa [H₂, C, sixNodeCanonicalWeightOrbit, hreturn] using
      sixNodeActualPureNormalEnergyPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (2 : Fin 4)
  have hbaseH₃ : H₃ 0 = C := by
    simpa [H₃, C, sixNodeCanonicalWeightOrbit, hreturn, hHnext] using
      sixNodeActualPureNormalEnergyPhase_zero_eq_orbit
        hlam hw hsum hfixed hcoprime u (3 : Fin 4)
  have hzeroJets := sixNodeActualPureNormal_phaseZero_firstJets
    hlam hw hsum hfixed hcoprime hu
  have hhalfZero := sixNodeActualPureNormal_phaseZero_halfJets
    hlam hw hsum hfixed hcoprime hu
  have hE₀ : sixNodeTangentOrbitEnergyVariation lam w z 0 = 0 := by
    simpa [z, W₀] using hzeroJets.1
  have hk₀ : k₀ = 0 := by simpa [k₀, z, W₀] using hzeroJets.2.1
  have hu₀ : sixNodeTangentOrbitNormalVariation lam w z 0 = u := by
    simpa [z, W₀] using hzeroJets.2.2
  have hell₀ : ell₀ = 0 := by
    simpa [ell₀, L₀] using hhalfZero.2.1
  have ha₀ : a₀ = 0 := by
    simpa [a₀, U₀] using hhalfZero.2.2
  have hzsum : ∑ i : Fin 6, z i = 0 := by
    simpa [z, W₀] using sixNodeActualPureNormalWeightCurve_deriv_sum_zero
      hlam hw hsum hfixed hcoprime u
  have hErels := sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase
    hlam hw hsum hzsum hfixed
  have hE₁ : sixNodeTangentOrbitEnergyVariation lam w z 1 = 0 :=
    hErels.1.trans hE₀
  have hE₂ : sixNodeTangentOrbitEnergyVariation lam w z 2 = 0 :=
    hErels.2.1.trans hE₀
  have hE₃ : sixNodeTangentOrbitEnergyVariation lam w z 3 = 0 :=
    hErels.2.2.trans hE₀
  have hp₂ : sixNodeTangentOrbitCubicVariation lam w z 2 = p := by
    simpa [p] using sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase
      (z := z) hlam hw hfixed
  have hp₃ : sixNodeTangentOrbitCubicVariation lam w z 3 = q := by
    simpa [q] using sixNodeTangentOrbitCubicVariation_three_eq_onePhase
      (z := z) hlam hw hfixed
  have hshear := sixNode_quadraticVariation_tangentPhase_relations
    (z := z) hlam hw hfixed
  change sixNodeFactorRemainder K
      (D * sixNodeTangentOrbitNormalVariation lam w z 0) =
        Polynomial.C C * (k₀ - k₁) ∧
      k₂ - k₁ = k₁ - k₀ at hshear
  have hKroots' : K =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma) := by
    simpa [K] using hKroots
  rw [hk₀, hu₀, hKroots',
    sixNodeFactorRemainder_pureRootNormal] at hshear
  have hCd : C * d = -D.eval sigma := by
    dsimp [d]
    field_simp [hCne]
  have hk₁ : k₁ = Polynomial.C d * u := by
    apply Polynomial.funext
    intro t
    have ht : D.eval sigma * (t - rho) = C * (-k₁.eval t) := by
      simpa only [Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero,
        Polynomial.eval_neg, zero_sub] using
        congrArg (fun F : Polynomial ℝ ↦ F.eval t) hshear.1
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [show u.eval t = t - rho by simp [u]]
    apply mul_left_cancel₀ hCne
    rw [← mul_assoc, hCd]
    linear_combination ht
  have hk₂ : k₂ = Polynomial.C (2 * d) * u := by
    have hr := hshear.2
    rw [hk₁] at hr
    calc
      k₂ = (Polynomial.C d * u) + (Polynomial.C d * u) := by
        linear_combination hr
      _ = Polynomial.C (2 * d) * u := by
        simp only [map_mul, map_ofNat]
        ring
  have hfirstPhase := sixNode_tangentOrbit_factorPhase_zero_identity
    (z := z) hlam hw hfixed
  change Polynomial.C C * k₀ + K * (p * Q + P * q) =
      D * sixNodeTangentOrbitNormalVariation lam w z 0 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 1) * K +
          Polynomial.C C * k₁ at hfirstPhase
  rw [hk₀, hu₀, hE₁, hk₁] at hfirstPhase
  have hcubic : p * Q + P * q = J := by
    apply (mul_left_cancel₀ (show K ≠ 0 by
      rw [hKroots']
      exact ((Polynomial.monic_X_sub_C rho).mul
        (Polynomial.monic_X_sub_C sigma)).ne_zero))
    have hpure := sixNode_pureRootNormal_division D rho sigma
    dsimp [P, Q, K, C, D, p, q, J] at hfirstPhase ⊢
    rw [hKroots] at hfirstPhase ⊢
    calc
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * (p * Q + P * q) =
          D * u + Polynomial.C C * (Polynomial.C d * u) := by
        simpa [u] using hfirstPhase
      _ = ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * J := by
        rw [hpure]
        rw [← mul_assoc, ← Polynomial.C_mul]
        have hscale : C * d = -D.eval sigma := by
          dsimp [d]
          field_simp [hCne]
        rw [hscale, map_neg]
        ring
  have hraw₀ := sixNodeActualPureNormal_factor_halfSecond_identity
    hlam hw hsum hfixed hcoprime u 0 (by omega) hE₁
  have hraw₁ := sixNodeActualPureNormal_factor_halfSecond_identity
    hlam hw hsum hfixed hcoprime u 1 (by omega) hE₂
  have hraw₂ := sixNodeActualPureNormal_factor_halfSecond_identity
    hlam hw hsum hfixed hcoprime u 2 (by omega) hE₃
  change ell₀ * A₀ 0 * A₁ 0 + L₀ 0 * x₀ * A₁ 0 +
      L₀ 0 * A₀ 0 * x₁ + k₀ * p * A₁ 0 +
      k₀ * A₀ 0 * q + L₀ 0 * p * q =
    D * (ell₀ + a₀) + Polynomial.C eta₁ * L₀ 0 +
      Polynomial.C (H₁ 0) * ell₁ at hraw₀
  change ell₁ * A₁ 0 * A₂ 0 + L₁ 0 * x₁ * A₂ 0 +
      L₁ 0 * A₁ 0 * x₂ + k₁ * q * A₂ 0 +
      k₁ * A₁ 0 *
        sixNodeTangentOrbitCubicVariation lam w z 2 +
      L₁ 0 * q * sixNodeTangentOrbitCubicVariation lam w z 2 =
    D * (ell₁ + a₁) + Polynomial.C eta₂ * L₁ 0 +
      Polynomial.C (H₂ 0) * ell₂ at hraw₁
  change ell₂ * A₂ 0 * A₃ 0 + L₂ 0 * x₂ * A₃ 0 +
      L₂ 0 * A₂ 0 * x₃ + k₂ *
        sixNodeTangentOrbitCubicVariation lam w z 2 * A₃ 0 +
      k₂ * A₂ 0 * sixNodeTangentOrbitCubicVariation lam w z 3 +
      L₂ 0 * sixNodeTangentOrbitCubicVariation lam w z 2 *
        sixNodeTangentOrbitCubicVariation lam w z 3 =
    D * (ell₂ + a₂) + Polynomial.C eta₃ * L₂ 0 +
      Polynomial.C (H₃ 0) * ell₃ at hraw₂
  rw [hbaseA₀, hbaseA₁, hbaseL₀, hbaseH₁,
    hell₀, ha₀, hk₀] at hraw₀
  rw [hbaseA₁, hbaseA₂, hbaseL₁, hbaseH₂,
    hp₂, hk₁] at hraw₁
  rw [hbaseA₂, hbaseA₃, hbaseL₂, hbaseH₃,
    hp₂, hp₃, hk₂] at hraw₂
  have hcross₁ : (Polynomial.C d * u) * q * P +
      (Polynomial.C d * u) * Q * p = Polynomial.C d * (u * J) := by
    calc
      _ = Polynomial.C d * u * (p * Q + P * q) := by ring
      _ = _ := by rw [hcubic]; ring
  have hcross₂ : (Polynomial.C (2 * d) * u) * p * Q +
      (Polynomial.C (2 * d) * u) * P * q =
        Polynomial.C (2 * d) * (u * J) := by
    calc
      _ = Polynomial.C (2 * d) * u * (p * Q + P * q) := by ring
      _ = _ := by rw [hcubic]; ring
  have hphase₀ : K * Q * x₀ + K * P * x₁ + K * p * q =
      Polynomial.C eta₁ * K + Polynomial.C C * ell₁ := by
    linear_combination hraw₀
  have hphase₁ : Polynomial.C C * ell₁ + K * P * x₁ +
      K * Q * x₂ + K * p * q + Polynomial.C d * (u * J) =
    D * a₁ + Polynomial.C eta₂ * K + Polynomial.C C * ell₂ := by
    rw [← hcross₁]
    linear_combination hraw₁ - ell₁ * hfixed
  have hphase₂ : Polynomial.C C * ell₂ + K * Q * x₂ +
      K * P * x₃ + K * p * q + Polynomial.C (2 * d) * (u * J) =
    D * a₂ + Polynomial.C eta₃ * K + Polynomial.C C * ell₃ := by
    rw [← hcross₂]
    linear_combination hraw₂ - ell₂ * hfixed
  have hPmonic : Polynomial.IsMonicOfDegree P 3 := by
    simpa [P] using sixNodeCanonicalCubic_isMonicOfDegree lam w
  have hQmonic : Polynomial.IsMonicOfDegree Q 3 := by
    simpa [Q] using sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam w)
  have ha₁deg : a₁.natDegree ≤ 1 :=
    sixNodeAffineHalfSecondJet_natDegree_le_one U₁
  have ha₂deg : a₂.natDegree ≤ 1 :=
    sixNodeAffineHalfSecondJet_natDegree_le_one U₂
  have hell₁deg : ell₁.natDegree ≤ 1 :=
    sixNodeQuadraticHalfSecondJet_natDegree_le_one L₁
  have hell₂deg : ell₂.natDegree ≤ 1 :=
    sixNodeQuadraticHalfSecondJet_natDegree_le_one L₂
  have hell₃deg : ell₃.natDegree ≤ 1 :=
    sixNodeQuadraticHalfSecondJet_natDegree_le_one L₃
  have hresponse := sixNode_threePhase_halfJet_curvature_eval_first
    hPmonic hQmonic (by simpa [P] using hPrho) (by simpa [Q] using hQrho)
    hd rfl (by simpa [P, Q, D, C] using hfixed)
    ha₁deg ha₂deg hell₁deg hell₂deg hell₃deg
    (by simpa [K, u, J, hKroots] using hphase₀)
    (by simpa [K, u, J, hKroots] using hphase₁)
    (by simpa [K, u, J, hKroots] using hphase₂)
  simpa [a₂, U₂, P, Q, D, C] using hresponse

theorem sixNodeActualPureNormal_halfNormalPhase_two_eval_second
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
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma ≠ 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma ≠ 0)
    (hDrho : (sixNodeNodalPolynomial lam).eval rho ≠ 0) :
    (sixNodeAffineHalfSecondJet
      (sixNodeActualPureNormalNormalPhase
        hlam hw hsum hfixed hcoprime
          (Polynomial.X - Polynomial.C sigma) 2)).eval sigma =
      sixNodeSecondRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  have hKswap : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C sigma) *
        (Polynomial.X - Polynomial.C rho) := by
    rw [hKroots]
    ring
  have h := sixNodeActualPureNormal_halfNormalPhase_two_eval_first
    hlam hw hsum hfixed hcoprime hKswap hPsigma hQsigma hDrho
  simpa [sixNodeFirstRootCurvature, sixNodeSecondRootCurvature] using h

theorem sixNodeActualRootCurvatureB_eval_first_eq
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
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : (sixNodeCanonicalCubic lam w).eval rho ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho ≠ 0)
    (hDsigma : (sixNodeNodalPolynomial lam).eval sigma ≠ 0) :
    (sixNodeActualRootCurvatureB
      hlam hw hsum hfixed hcoprime
        (Polynomial.X - Polynomial.C rho)
        (Polynomial.X - Polynomial.C rho)).eval rho =
      sixNodeFirstRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  calc
    _ = (sixNodeAffineHalfSecondJet
        (sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime
            (Polynomial.X - Polynomial.C rho) 2)).eval rho :=
      sixNodeActualRootCurvatureB_eval_eq_halfNormalPhase_two
        hlam hw hsum hfixed hcoprime
          (Polynomial.natDegree_X_sub_C_le rho) rho
    _ = _ := sixNodeActualPureNormal_halfNormalPhase_two_eval_first
      hlam hw hsum hfixed hcoprime hKroots hPrho hQrho hDsigma

theorem sixNodeActualRootCurvatureB_eval_second_eq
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
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma ≠ 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma ≠ 0)
    (hDrho : (sixNodeNodalPolynomial lam).eval rho ≠ 0) :
    (sixNodeActualRootCurvatureB
      hlam hw hsum hfixed hcoprime
        (Polynomial.X - Polynomial.C sigma)
        (Polynomial.X - Polynomial.C sigma)).eval sigma =
      sixNodeSecondRootCurvature
        (sixNodeCanonicalCubic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
        (sixNodeNodalPolynomial lam)
        (threeStepWeightEnergy lam w) rho sigma := by
  calc
    _ = (sixNodeAffineHalfSecondJet
        (sixNodeActualPureNormalNormalPhase
          hlam hw hsum hfixed hcoprime
            (Polynomial.X - Polynomial.C sigma) 2)).eval sigma :=
      sixNodeActualRootCurvatureB_eval_eq_halfNormalPhase_two
        hlam hw hsum hfixed hcoprime
          (Polynomial.natDegree_X_sub_C_le sigma) sigma
    _ = _ := sixNodeActualPureNormal_halfNormalPhase_two_eval_second
      hlam hw hsum hfixed hcoprime hKroots hPsigma hQsigma hDrho

theorem hasSixNodeActualRootCurvatureEvaluations_actual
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
    (hKroots : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hPrho : (sixNodeCanonicalCubic lam w).eval rho ≠ 0)
    (hQrho : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval rho ≠ 0)
    (hPsigma : (sixNodeCanonicalCubic lam w).eval sigma ≠ 0)
    (hQsigma : (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam w)).eval sigma ≠ 0)
    (hDrho : (sixNodeNodalPolynomial lam).eval rho ≠ 0)
    (hDsigma : (sixNodeNodalPolynomial lam).eval sigma ≠ 0) :
    HasSixNodeActualRootCurvatureEvaluations
      (sixNodeActualRootCurvatureB hlam hw hsum hfixed hcoprime)
      (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))
      (sixNodeNodalPolynomial lam)
      (threeStepWeightEnergy lam w) rho sigma := by
  exact ⟨sixNodeActualRootCurvatureB_eval_first_eq
      hlam hw hsum hfixed hcoprime hKroots hPrho hQrho hDsigma,
    sixNodeActualRootCurvatureB_eval_second_eq
      hlam hw hsum hfixed hcoprime hKroots hPsigma hQsigma hDrho⟩

end

end ProofProject
