module

public import ProofProject.SixNodeOneFaceRetainedRootFaceIncidence
public import ProofProject.SixNodeSignedSourceRootOuterRankTwoLocalContinuity

@[expose] public section


/-!
# Full-neighbourhood endpoint recovery in a one-face chart

The signed one-face chart stores the omitted endpoint weight as the square
of its amplitude.  The explicit endpoint recovery formula is algebraic on
the whole nearby regular chart, including the zero-amplitude face; no
common-normal or punctured-amplitude hypothesis is needed.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 8000000

/-- The normalized upper-root increment is even in the signed
one-face amplitude. -/
theorem sixNodeOneFaceUpperRootGapNormalizedIncrement_neg
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (v : sixNodeOneFaceRetainedTangent alpha) (x : ℝ) :
    sixNodeOneFaceUpperRootGapNormalizedIncrement
          lam base alpha pivot (v, -x) =
      sixNodeOneFaceUpperRootGapNormalizedIncrement
          lam base alpha pivot (v, x) := by
  unfold sixNodeOneFaceUpperRootGapNormalizedIncrement
    sixNodeOneFaceUpperRootIncrement sixNodeOneFaceReturnedUpperRoot
    sixNodeOneFaceCurrentUpperRoot
    sixNodeOneFaceReturnedQuadraticCoefficients
    sixNodeOneFaceCurrentQuadraticCoefficients
  rw [sixNodeOneFaceWeight_neg base alpha pivot v x]

/-- The normalized lower-root increment is even in the signed
one-face amplitude. -/
theorem sixNodeOneFaceLowerRootGapNormalizedIncrement_neg
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (v : sixNodeOneFaceRetainedTangent alpha) (x : ℝ) :
    sixNodeOneFaceLowerRootGapNormalizedIncrement
          lam base alpha pivot (v, -x) =
      sixNodeOneFaceLowerRootGapNormalizedIncrement
          lam base alpha pivot (v, x) := by
  unfold sixNodeOneFaceLowerRootGapNormalizedIncrement
    sixNodeOneFaceLowerRootIncrement sixNodeOneFaceReturnedLowerRoot
    sixNodeOneFaceCurrentLowerRoot
    sixNodeOneFaceReturnedQuadraticCoefficients
    sixNodeOneFaceCurrentQuadraticCoefficients
  rw [sixNodeOneFaceWeight_neg base alpha pivot v x]

/-- On a lower endpoint chart, the amplitude square is the lower root gap
times the endpoint-selected recovery unit throughout a neighbourhood. -/
theorem eventually_sixNodeOneFaceLower_endpoint_recovery_full_neighborhood
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam alpha)) * (X - C sigma₀))
    (horder : lam alpha < sigma₀) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      p.2 ^ 2 =
        sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot p *
          sixNodeLowerRootGapWeight lam
            (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p) := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hW₀ : W origin = base := by
    simpa only [W, origin] using
      sixNodeOneFaceWeight_origin base alpha pivot
  obtain ⟨hrhoA, hsigmaA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  obtain ⟨hrho₀, hsigma₀⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK horder
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hcont := hsigmaA.continuousAt.sub hrhoA.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      rw [show rho origin = lam alpha by simpa only [rho] using hrho₀,
        show sigma origin = sigma₀ by simpa only [sigma] using hsigma₀]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hcubicBase :
      (sixNodeCanonicalCubic lam base).eval (lam alpha) ≠ 0 := by
    rcases halpha with rfl | rfl
    · exact hP.2.1.ne'
    · exact hP.2.2.1.ne'
  have hcubicCont : ContinuousAt
      (fun p ↦ (sixNodeCanonicalCubic lam (W p)).eval (lam alpha))
      origin := by
    exact continuousAt_sixNodeCanonicalCubic_eval_comp hW.continuousAt
      continuousAt_const (by simpa only [hW₀] using hdet)
  have hcubicNe : ∀ᶠ p in nhds origin,
      (sixNodeCanonicalCubic lam (W p)).eval (lam alpha) ≠ 0 := by
    have hbase :
        (sixNodeCanonicalCubic lam (W origin)).eval (lam alpha) ≠ 0 := by
      simpa only [hW₀] using hcubicBase
    exact hcubicCont (eventually_ne_nhds hbase)
  have hrhoAway : ∀ᶠ p in nhds origin,
      (alpha = 1 ∧ rho p ≠ lam 2) ∨
        (alpha = 2 ∧ rho p ≠ lam 1) := by
    rcases halpha with halpha | halpha
    · have hbase : rho origin ≠ lam 2 := by
        rw [show rho origin = lam alpha by simpa only [rho] using hrho₀,
          halpha]
        exact ne_of_lt hord.2.1
      have hne := hrhoA.continuousAt (eventually_ne_nhds hbase)
      filter_upwards [hne] with p hp
      exact Or.inl ⟨halpha, hp⟩
    · have hbase : rho origin ≠ lam 1 := by
        rw [show rho origin = lam alpha by simpa only [rho] using hrho₀,
          halpha]
        exact ne_of_gt hord.2.1
      have hne := hrhoA.continuousAt (eventually_ne_nhds hbase)
      filter_upwards [hne] with p hp
      exact Or.inr ⟨halpha, hp⟩
  filter_upwards [hregular, hrootOrder, hcubicNe, hrhoAway] with
      p hreg hrs hcubic haway
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hKroots : K = (X - C rhoP) * (X - C sigmaP) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hweight : w alpha = p.2 ^ 2 := by
    simpa only [w, W] using
      sixNodeOneFaceWeight_alpha hbaseAlpha hap p
  have hrecover : w alpha =
      sixNodeLowerRootGapWeight lam rhoP *
        sixNodeOneFaceLowerRootRecoveryUnit lam base alpha pivot p := by
    rcases haway with ⟨halpha, haway⟩ | ⟨halpha, haway⟩
    · subst alpha
      simpa only [w, W, rhoP, rho, sigmaP, sigma,
        sixNodeOneFaceLowerRootRecoveryUnit,
        sixNodeExplicitLowerEndpointRecoveryUnit, if_pos] using
          weight_one_eq_lowerGap_mul_explicitLeftEndpointRecoveryUnit
            hord.injective hreg.1 hreg.2.1 hKroots hcubic haway
    · subst alpha
      simpa only [w, W, rhoP, rho, sigmaP, sigma,
        sixNodeOneFaceLowerRootRecoveryUnit,
        sixNodeExplicitLowerEndpointRecoveryUnit,
        if_neg (by decide : (2 : Fin 6) ≠ 1)] using
          weight_two_eq_lowerGap_mul_explicitRightEndpointRecoveryUnit
            hord.injective hreg.1 hreg.2.1 hKroots hcubic haway
  rw [hweight] at hrecover
  simpa [mul_comm] using hrecover

/-- On an upper endpoint chart, the amplitude square is the upper root gap
times the endpoint-selected recovery unit throughout a neighbourhood. -/
theorem eventually_sixNodeOneFaceUpper_endpoint_recovery_full_neighborhood
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C (lam alpha)))
    (horder : rho₀ < lam alpha) :
    ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      p.2 ^ 2 =
        sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot p *
          sixNodeUpperRootGapWeight lam
            (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p) := by
  let Source := SixNodeOneFaceWeightChartSpace alpha
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W : Source → Fin 6 → ℝ :=
    sixNodeOneFaceWeight base alpha pivot
  let rho : Source → ℝ :=
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot
  let sigma : Source → ℝ :=
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hW₀ : W origin = base := by
    simpa only [W, origin] using
      sixNodeOneFaceWeight_origin base alpha pivot
  obtain ⟨hrhoA, hsigmaA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hK horder
  obtain ⟨hrho₀, hsigma₀⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK horder
  have hregular := eventually_sixNodeOneFaceWeight_regular_denominators
    (alpha := alpha) (pivot := pivot) hdet henergy hdetNext henergyNext
  have hrootOrder : ∀ᶠ p in nhds origin, rho p < sigma p := by
    have hcont := hsigmaA.continuousAt.sub hrhoA.continuousAt
    have hpos : 0 < sigma origin - rho origin := by
      rw [show rho origin = rho₀ by simpa only [rho] using hrho₀,
        show sigma origin = lam alpha by simpa only [sigma] using hsigma₀]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  have hcubicBase :
      (sixNodeCanonicalCubic lam base).eval (lam alpha) ≠ 0 := by
    rcases halpha with rfl | rfl
    · exact hP.2.2.2.1.ne
    · exact hP.2.2.2.2.1.ne
  have hcubicCont : ContinuousAt
      (fun p ↦ (sixNodeCanonicalCubic lam (W p)).eval (lam alpha))
      origin := by
    exact continuousAt_sixNodeCanonicalCubic_eval_comp hW.continuousAt
      continuousAt_const (by simpa only [hW₀] using hdet)
  have hcubicNe : ∀ᶠ p in nhds origin,
      (sixNodeCanonicalCubic lam (W p)).eval (lam alpha) ≠ 0 := by
    have hbase :
        (sixNodeCanonicalCubic lam (W origin)).eval (lam alpha) ≠ 0 := by
      simpa only [hW₀] using hcubicBase
    exact hcubicCont (eventually_ne_nhds hbase)
  have hsigmaAway : ∀ᶠ p in nhds origin,
      (alpha = 3 ∧ sigma p ≠ lam 4) ∨
        (alpha = 4 ∧ sigma p ≠ lam 3) := by
    rcases halpha with halpha | halpha
    · have hbase : sigma origin ≠ lam 4 := by
        rw [show sigma origin = lam alpha by
          simpa only [sigma] using hsigma₀, halpha]
        exact ne_of_lt hord.2.2.2.1
      have hne := hsigmaA.continuousAt (eventually_ne_nhds hbase)
      filter_upwards [hne] with p hp
      exact Or.inl ⟨halpha, hp⟩
    · have hbase : sigma origin ≠ lam 3 := by
        rw [show sigma origin = lam alpha by
          simpa only [sigma] using hsigma₀, halpha]
        exact ne_of_gt hord.2.2.2.1
      have hne := hsigmaA.continuousAt (eventually_ne_nhds hbase)
      filter_upwards [hne] with p hp
      exact Or.inr ⟨halpha, hp⟩
  filter_upwards [hregular, hrootOrder, hcubicNe, hsigmaAway] with
      p hreg hrs hcubic haway
  let w := W p
  let rhoP := rho p
  let sigmaP := sigma p
  let K := sixNodeExplicitRecoveredQuadratic lam w
  have hKmonic : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hord.injective hreg.1 hreg.2.1
  have hKroots : K = (X - C rhoP) * (X - C sigmaP) :=
    monicQuadratic_eq_factored_formula_roots hKmonic hrs
  have hweight : w alpha = p.2 ^ 2 := by
    simpa only [w, W] using
      sixNodeOneFaceWeight_alpha hbaseAlpha hap p
  have hrecover : w alpha =
      sixNodeUpperRootGapWeight lam sigmaP *
        sixNodeOneFaceUpperRootRecoveryUnit lam base alpha pivot p := by
    rcases haway with ⟨halpha, haway⟩ | ⟨halpha, haway⟩
    · subst alpha
      simpa only [w, W, rhoP, rho, sigmaP, sigma,
        sixNodeOneFaceUpperRootRecoveryUnit,
        sixNodeExplicitUpperEndpointRecoveryUnit, if_pos] using
          weight_three_eq_upperGap_mul_explicitLeftEndpointRecoveryUnit
            hord.injective hreg.1 hreg.2.1 hKroots hcubic haway
    · subst alpha
      simpa only [w, W, rhoP, rho, sigmaP, sigma,
        sixNodeOneFaceUpperRootRecoveryUnit,
        sixNodeExplicitUpperEndpointRecoveryUnit,
        if_neg (by decide : (4 : Fin 6) ≠ 3)] using
          weight_four_eq_upperGap_mul_explicitRightEndpointRecoveryUnit
            hord.injective hreg.1 hreg.2.1 hKroots hcubic haway
  rw [hweight] at hrecover
  simpa [mul_comm] using hrecover

end

end ProofProject
