module

public import ProofProject.AnalyticHadamardJetDivision
public import ProofProject.AnalyticImplicitFunction

@[expose] public section


/-!
# Higher-order analytic Hadamard division

The returned proof uses cubic division and division at a translated
passive base point. These lemmas extend the existing shared module without
changing the s=3 import closure.
-/

namespace ProofProject

noncomputable section

open Filter Asymptotics Set

set_option maxHeartbeats 3000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Analytic cubic division in one distinguished coordinate.  Instead of
asking for a separately formalized second directional derivative, the last
vanishing coefficient is detected by the pointwise cubic order of the
one-dimensional slices.  This is the form naturally produced by the
weighted Taylor calculation. -/
theorem exists_analyticAt_cube_factor_last
    {f : P × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hface : ∀ᶠ p in nhds (0 : P), f (p, 0) = 0)
    (hlinear : ∀ᶠ p in nhds (0 : P),
      fderiv ℝ f (p, 0) (0, 1) = 0)
    (hcubic : ∀ᶠ p in nhds (0 : P),
      (fun t : ℝ ↦ f (p, t)) =O[nhds 0] (fun t : ℝ ↦ t ^ 3)) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds (0 : P × ℝ), f x = x.2 ^ 3 * q x := by
  obtain ⟨q₂, hq₂, hdiv₂⟩ :=
    exists_analyticAt_sq_factor_last hf hface hlinear
  have hq₂face : ∀ᶠ p in nhds (0 : P), q₂ (p, 0) = 0 := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hdiv₂
    have hqAnalytic : ∀ᶠ x in nhds (0 : P × ℝ), AnalyticAt ℝ q₂ x :=
      hq₂.eventually_analyticAt
    obtain ⟨Uq, hUq, Vq, hVq, hUVq⟩ :=
      mem_nhds_prod_iff.mp hqAnalytic
    filter_upwards [hU, hUq, hcubic] with p hp hpq hO
    have hdivSlice : ∀ᶠ t in nhds (0 : ℝ),
        f (p, t) = t ^ 2 * q₂ (p, t) := by
      filter_upwards [hV] with t ht
      exact hUV ⟨hp, ht⟩
    have hqAt : AnalyticAt ℝ q₂ (p, 0) :=
      hUVq ⟨hpq, mem_of_mem_nhds hVq⟩
    let l : Filter ℝ := nhdsWithin 0 ({0}ᶜ : Set ℝ)
    have hne : ∀ᶠ t : ℝ in l, t ^ 2 ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero _ ht
    have hmul : (fun t : ℝ ↦ t ^ 2 * q₂ (p, t)) =O[l]
        (fun t : ℝ ↦ t ^ 3) := by
      exact (hO.mono inf_le_left).congr'
        (hdivSlice.filter_mono inf_le_left)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hquot : (fun t : ℝ ↦ q₂ (p, t)) =O[l]
        (fun t : ℝ ↦ t) := by
      have hraw := (isBigO_mul_iff_isBigO_div hne).mp hmul
      apply hraw.congr' (Filter.Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [self_mem_nhdsWithin] with t ht
      field_simp [ht]
    have htSmall : (fun t : ℝ ↦ t) =o[l] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 (tendsto_id.mono_left inf_le_left)
    have hzero : Tendsto (fun t : ℝ ↦ q₂ (p, t)) l (nhds 0) :=
      (isLittleO_one_iff ℝ).1 (hquot.trans_isLittleO htSmall)
    have hvalue : Tendsto (fun t : ℝ ↦ q₂ (p, t)) l
        (nhds (q₂ (p, 0))) := by
      have hslice : ContinuousAt (fun t : ℝ ↦ q₂ (p, t)) 0 := by
        let insert : ℝ → P × ℝ := fun t ↦ (p, t)
        have hi : ContinuousAt insert 0 := by
          dsimp only [insert]
          fun_prop
        change ContinuousAt (q₂ ∘ insert) 0
        exact hqAt.continuousAt.comp hi
      exact hslice.tendsto.mono_left inf_le_left
    exact (tendsto_nhds_unique hzero hvalue).symm
  obtain ⟨q₃, hq₃, hdiv₃⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hq₂ hq₂face
  refine ⟨q₃, hq₃, ?_⟩
  filter_upwards [hdiv₂, hdiv₃] with x hx₂ hx₃
  rw [hx₂, hx₃]
  ring

/-! ## Division over a translated passive base point -/

/-- Analytic square division with the passive variables centred at an
arbitrary point. Keeping the distinguished coordinate centred at zero is
the form used by the weighted scaling: at scale zero the physical
displacement vanishes, but the unscaled direction variables need not. -/
theorem exists_analyticAt_sq_factor_last_at
    {f : P × ℝ → ℝ} {p₀ : P}
    (hf : AnalyticAt ℝ f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (hlinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ f (p, 0) (0, 1) = 0) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q (p₀, 0) ∧
      ∀ᶠ x in nhds (p₀, 0), f x = x.2 ^ 2 * q x := by
  let translate : P × ℝ → P × ℝ := fun x ↦ (p₀ + x.1, x.2)
  let untranslate : P × ℝ → P × ℝ := fun x ↦ (x.1 - p₀, x.2)
  let g : P × ℝ → ℝ := f ∘ translate
  have htranslateAnalytic : AnalyticAt ℝ translate 0 := by
    dsimp only [translate]
    exact (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have htranslateZero : translate 0 = (p₀, 0) := by
    simp [translate]
  have hg : AnalyticAt ℝ g 0 := by
    exact hf.comp_of_eq htranslateAnalytic htranslateZero
  have hbaseTendsto : Tendsto (fun p : P ↦ p₀ + p)
      (nhds 0) (nhds p₀) := by
    have h : ContinuousAt (fun p : P ↦ p₀ + p) 0 := by fun_prop
    simpa using h.tendsto
  have hgface : ∀ᶠ p in nhds (0 : P), g (p, 0) = 0 := by
    filter_upwards [hbaseTendsto.eventually hface] with p hp
    simpa only [g, Function.comp_apply, translate] using hp
  have htranslatedAnalytic : ∀ᶠ p in nhds (0 : P),
      AnalyticAt ℝ f (p₀ + p, 0) ∧ AnalyticAt ℝ g (p, 0) := by
    have hinsert : Tendsto (fun p : P ↦ ((p, 0) : P × ℝ))
        (nhds 0) (nhds 0) := by
      change ContinuousAt (fun p : P ↦ ((p, 0) : P × ℝ)) 0
      fun_prop
    have hfNear := hinsert.eventually hg.eventually_analyticAt
    have htarget : Tendsto (fun p : P ↦ ((p₀ + p, 0) : P × ℝ))
        (nhds 0) (nhds (p₀, 0)) := by
      exact hbaseTendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [htarget.eventually hf.eventually_analyticAt, hfNear]
      with p hfp hgp
    exact ⟨hfp, hgp⟩
  have hglinear : ∀ᶠ p in nhds (0 : P),
      fderiv ℝ g (p, 0) (0, 1) = 0 := by
    filter_upwards [hbaseTendsto.eventually hlinear, htranslatedAnalytic]
      with p hp ha
    calc
      fderiv ℝ g (p, 0) (0, 1) =
          deriv (fun t ↦ g (p, t)) 0 := by
        simpa [ContinuousLinearMap.comp_apply] using
          AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice ha.2
      _ = deriv (fun t ↦ f (p₀ + p, t)) 0 := by
        rfl
      _ = fderiv ℝ f (p₀ + p, 0) (0, 1) := by
        symm
        simpa [ContinuousLinearMap.comp_apply] using
          AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice ha.1
      _ = 0 := hp
  obtain ⟨q₀, hq₀, hdiv₀⟩ :=
    exists_analyticAt_sq_factor_last hg hgface hglinear
  let q : P × ℝ → ℝ := q₀ ∘ untranslate
  have huntranslateAnalytic : AnalyticAt ℝ untranslate (p₀, 0) := by
    dsimp only [untranslate]
    exact (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  have huntranslateBase : untranslate (p₀, 0) = 0 := by
    simp [untranslate]
  have hq : AnalyticAt ℝ q (p₀, 0) :=
    hq₀.comp_of_eq huntranslateAnalytic huntranslateBase
  have huntranslateTendsto : Tendsto untranslate
      (nhds (p₀, 0)) (nhds 0) := by
    rw [← huntranslateBase]
    exact huntranslateAnalytic.continuousAt
  refine ⟨q, hq, ?_⟩
  filter_upwards [huntranslateTendsto.eventually hdiv₀] with x hx
  have hcancel : translate (untranslate x) = x := by
    rcases x with ⟨p, t⟩
    simp [translate, untranslate]
  simpa only [g, q, Function.comp_apply, hcancel] using hx

/-- Analytic cubic division with the passive variables centred at an
arbitrary point. -/
theorem exists_analyticAt_cube_factor_last_at
    {f : P × ℝ → ℝ} {p₀ : P}
    (hf : AnalyticAt ℝ f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (hlinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ f (p, 0) (0, 1) = 0)
    (hcubic : ∀ᶠ p in nhds p₀,
      (fun t : ℝ ↦ f (p, t)) =O[nhds 0] (fun t : ℝ ↦ t ^ 3)) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q (p₀, 0) ∧
      ∀ᶠ x in nhds (p₀, 0), f x = x.2 ^ 3 * q x := by
  let translate : P × ℝ → P × ℝ := fun x ↦ (p₀ + x.1, x.2)
  let untranslate : P × ℝ → P × ℝ := fun x ↦ (x.1 - p₀, x.2)
  let g : P × ℝ → ℝ := f ∘ translate
  have htranslateAnalytic : AnalyticAt ℝ translate 0 := by
    dsimp only [translate]
    exact (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have htranslateZero : translate 0 = (p₀, 0) := by
    simp [translate]
  have hg : AnalyticAt ℝ g 0 :=
    hf.comp_of_eq htranslateAnalytic htranslateZero
  have hbaseTendsto : Tendsto (fun p : P ↦ p₀ + p)
      (nhds 0) (nhds p₀) := by
    have h : ContinuousAt (fun p : P ↦ p₀ + p) 0 := by fun_prop
    simpa using h.tendsto
  have hgface : ∀ᶠ p in nhds (0 : P), g (p, 0) = 0 := by
    filter_upwards [hbaseTendsto.eventually hface] with p hp
    simpa only [g, Function.comp_apply, translate] using hp
  have htranslatedAnalytic : ∀ᶠ p in nhds (0 : P),
      AnalyticAt ℝ f (p₀ + p, 0) ∧ AnalyticAt ℝ g (p, 0) := by
    have hinsert : Tendsto (fun p : P ↦ ((p, 0) : P × ℝ))
        (nhds 0) (nhds 0) := by
      change ContinuousAt (fun p : P ↦ ((p, 0) : P × ℝ)) 0
      fun_prop
    have hgNear := hinsert.eventually hg.eventually_analyticAt
    have htarget : Tendsto (fun p : P ↦ ((p₀ + p, 0) : P × ℝ))
        (nhds 0) (nhds (p₀, 0)) := by
      exact hbaseTendsto.prodMk_nhds tendsto_const_nhds
    filter_upwards [htarget.eventually hf.eventually_analyticAt, hgNear]
      with p hfp hgp
    exact ⟨hfp, hgp⟩
  have hglinear : ∀ᶠ p in nhds (0 : P),
      fderiv ℝ g (p, 0) (0, 1) = 0 := by
    filter_upwards [hbaseTendsto.eventually hlinear, htranslatedAnalytic]
      with p hp ha
    calc
      fderiv ℝ g (p, 0) (0, 1) =
          deriv (fun t ↦ g (p, t)) 0 := by
        simpa [ContinuousLinearMap.comp_apply] using
          AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice ha.2
      _ = deriv (fun t ↦ f (p₀ + p, t)) 0 := by
        rfl
      _ = fderiv ℝ f (p₀ + p, 0) (0, 1) := by
        symm
        simpa [ContinuousLinearMap.comp_apply] using
          AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice ha.1
      _ = 0 := hp
  have hgcubic : ∀ᶠ p in nhds (0 : P),
      (fun t : ℝ ↦ g (p, t)) =O[nhds 0] (fun t : ℝ ↦ t ^ 3) := by
    filter_upwards [hbaseTendsto.eventually hcubic] with p hp
    simpa only [g, Function.comp_apply, translate] using hp
  obtain ⟨q₀, hq₀, hdiv₀⟩ :=
    exists_analyticAt_cube_factor_last hg hgface hglinear hgcubic
  let q : P × ℝ → ℝ := q₀ ∘ untranslate
  have huntranslateAnalytic : AnalyticAt ℝ untranslate (p₀, 0) := by
    dsimp only [untranslate]
    exact (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  have huntranslateBase : untranslate (p₀, 0) = 0 := by
    simp [untranslate]
  have hq : AnalyticAt ℝ q (p₀, 0) :=
    hq₀.comp_of_eq huntranslateAnalytic huntranslateBase
  have huntranslateTendsto : Tendsto untranslate
      (nhds (p₀, 0)) (nhds 0) := by
    rw [← huntranslateBase]
    exact huntranslateAnalytic.continuousAt
  refine ⟨q, hq, ?_⟩
  filter_upwards [huntranslateTendsto.eventually hdiv₀] with x hx
  have hcancel : translate (untranslate x) = x := by
    rcases x with ⟨p, t⟩
    simp [translate, untranslate]
  simpa only [g, q, Function.comp_apply, hcancel] using hx

end

end ProofProject
