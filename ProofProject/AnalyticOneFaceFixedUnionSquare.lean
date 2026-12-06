module

public import ProofProject.AnalyticHorizontalNormalCrossingAmplitudeCancellation
public import ProofProject.AnalyticNormalizedReturnSquare
public import ProofProject.AnalyticPairSubmersionSquareDivision
public import ProofProject.AnalyticPairSquareZeroJet
public import ProofProject.PairSubmersionSquareJetCancellation

@[expose] public section


/-!
# The omitted-weight factor on a positive five-node edge

The fixed union at one missing signed amplitude is `(a,y*q)`.  A zero
first jet on `(a,y)=0` first gives `f = a²*A + y²*B`.  Cancelling the
passive square `y²` from the moving-normal square `(a,q)²` then gives
`f = a²*A' + y²*a*q*M + y²*q²*F`.

In particular, this retains the omitted squared weight in both error
terms.  It is stronger than a bound obtained from continuity alone.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 6000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A retained normal direction and the amplitude give independent
coordinates, without imposing any condition on the normal's amplitude derivative. -/
theorem amplitude_primary_surjective_of_retained_direction
    {a : V × ℝ → ℝ} {va : V}
    (haa : fderiv ℝ a 0 (va, 0) = 1) :
    Function.Surjective
      ((fderiv ℝ (fun x : V × ℝ ↦ x.2) 0).prod (fderiv ℝ a 0)) := by
  have hamp : fderiv ℝ (fun x : V × ℝ ↦ x.2) 0 =
      ContinuousLinearMap.snd ℝ V ℝ :=
    (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.fderiv
  rintro ⟨t, s⟩
  refine ⟨(0, t) + (s - t * fderiv ℝ a 0 (0, 1)) • (va, 0), ?_⟩
  apply Prod.ext
  · change fderiv ℝ (fun x : V × ℝ ↦ x.2) 0 _ = t
    rw [hamp]
    simp
  · change fderiv ℝ a 0 _ = s
    rw [map_add, map_smul, haa]
    have ht : ((0 : V), t) = t • ((0 : V), (1 : ℝ)) := by simp
    rw [ht, map_smul]
    simp only [smul_eq_mul]
    ring

/-- The horizontal and primary coordinates in a normal-crossing chart
are an actual submersion even where the opposite normal is singular. -/
theorem HorizontalNormalCrossingChartData.horizontal_primary_surjective
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a q horizontal : E → ℝ} {x0 : E}
    (d : HorizontalNormalCrossingChartData (P := P) a q horizontal x0) :
    Function.Surjective ((fderiv ℝ horizontal x0).prod (fderiv ℝ a x0)) := by
  let Coord := (((P × ℝ) × ℝ) × ℝ) × ℝ
  let hp : Coord →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp
      ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
        ((ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ (((P × ℝ) × ℝ) × ℝ) ℝ)))
  let ap : Coord →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (((P × ℝ) × ℝ) × ℝ) ℝ
  have hH : fderiv ℝ horizontal x0 = hp.comp d.chart'.toContinuousLinearMap := by
    have heq : horizontal =ᶠ[nhds x0] (fun x ↦ (d.chart x).1.1.1.2) := d.horizontal_eq
    rw [heq.fderiv_eq]
    exact (hp.hasFDerivAt.comp x0 d.chart_hasFDerivAt).fderiv
  have hA : fderiv ℝ a x0 = ap.comp d.chart'.toContinuousLinearMap := by
    have heq : a =ᶠ[nhds x0] (fun x ↦ (d.chart x).2) := d.primary_eq
    rw [heq.fderiv_eq]
    exact (ap.hasFDerivAt.comp x0 d.chart_hasFDerivAt).fderiv
  rintro ⟨t, s⟩
  refine ⟨d.chart'.symm ((((0, t), 0), 0), s), ?_⟩
  apply Prod.ext
  · change fderiv ℝ horizontal x0 _ = t
    rw [hH]
    simp [hp]
    rfl
  · change fderiv ℝ a x0 _ = s
    rw [hA]
    simp [ap]
    rfl

/-- At a rank-two point the omitted amplitude is transverse to
both normal directions. Its square is a non-zero-divisor modulo the
ordinary normal square; the existing punctured-jet argument supplies the
cancellation also on the zero-amplitude face. -/
theorem AnalyticPairSquareMembershipAt.cancel_amplitude_square_of_retained_pair
    {B a q : V × ℝ → ℝ} {va vq : V}
    (hB : AnalyticAt ℝ B 0) (ha : AnalyticAt ℝ a 0)
    (hq : AnalyticAt ℝ q 0) (ha0 : a 0 = 0) (hq0 : q 0 = 0)
    (haa : fderiv ℝ a 0 (va, 0) = 1)
    (haq : fderiv ℝ a 0 (vq, 0) = 0)
    (hqa : fderiv ℝ q 0 (va, 0) = 0)
    (hqq : fderiv ℝ q 0 (vq, 0) = 1)
    (hproduct : AnalyticPairSquareMembershipAt
      (fun x ↦ x.2 ^ 2 * B x) a q 0) :
    AnalyticPairSquareMembershipAt B a q 0 := by
  let amp : V × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ V ℝ
  have hjet := eventually_corner_jet_of_pair_submersion_sq_linear_amplitude
    (vS := (vq, 0)) (vZ := (va, 0)) (eA := (0, 1)) amp
    hq.contDiffAt ha.contDiffAt hq0 ha0 hqq hqa haq haa rfl rfl rfl
    hB.contDiffAt
    (hproduct.eventually_zeroJet_on_common_zero.mono
      fun x hx hqx hax ↦ hx hax hqx)
  have hsurj : Function.Surjective
      ((fderiv ℝ q 0).prod (fderiv ℝ a 0)) := by
    rintro ⟨s, z⟩
    refine ⟨s • (vq, 0) + z • (va, 0), ?_⟩
    apply Prod.ext
    · change fderiv ℝ q 0 (s • (vq, 0) + z • (va, 0)) = s
      rw [map_add, map_smul, map_smul, hqq, hqa]
      simp
    · change fderiv ℝ a 0 (s • (vq, 0) + z • (va, 0)) = z
      rw [map_add, map_smul, map_smul, haq, haa]
      simp
  apply analyticPairSquareMembershipAt_of_pair_submersion hq ha hq0 ha0 hsurj hB
  have hdiff := hB.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  filter_upwards [hjet, hdiff] with x hx hdx
  intro hqx hax
  obtain ⟨hv, hd⟩ := hx hqx hax
  exact ⟨hv, hd ▸ hdx.hasFDerivAt⟩

/-- Evenness removes the mixed generator of a square involving one signed amplitude. The retained variable may be any finite-dimensional space. -/
theorem AnalyticPairSquareMembershipAt.exists_decomposition_without_cross_of_even_amplitude
    {f a : V × ℝ → ℝ}
    (hmem : AnalyticPairSquareMembershipAt f a (fun x ↦ x.2) 0)
    (hfEven : (fun x : V × ℝ ↦ f (x.1, -x.2)) =ᶠ[nhds 0] f)
    (haEven : (fun x : V × ℝ ↦ a (x.1, -x.2)) =ᶠ[nhds 0] a) :
    ∃ A B : V × ℝ → ℝ, AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
      ∀ᶠ x in nhds 0, f x = a x ^ 2 * A x + x.2 ^ 2 * B x := by
  obtain ⟨A₀, M₀, B₀, hA₀, hM₀, hB₀, hdecomp⟩ := hmem.toAnalyticData
  let r : V × ℝ → V × ℝ := fun x ↦ (x.1, -x.2)
  have hr : AnalyticAt ℝ r 0 := analyticAt_fst.prod analyticAt_snd.neg
  have hr0 : r 0 = 0 := by simp [r]
  have hrT : Tendsto r (nhds 0) (nhds 0) := by
    simpa only [hr0] using hr.continuousAt.tendsto
  have hAr : AnalyticAt ℝ (A₀ ∘ r) 0 := by
    exact (show AnalyticAt ℝ A₀ (r 0) by rw [hr0]; exact hA₀).comp hr
  have hMr : AnalyticAt ℝ (M₀ ∘ r) 0 := by
    exact (show AnalyticAt ℝ M₀ (r 0) by rw [hr0]; exact hM₀).comp hr
  have hBr : AnalyticAt ℝ (B₀ ∘ r) 0 := by
    exact (show AnalyticAt ℝ B₀ (r 0) by rw [hr0]; exact hB₀).comp hr
  let A : V × ℝ → ℝ := fun x ↦ (A₀ x + A₀ (r x)) / 2
  let M : V × ℝ → ℝ := fun x ↦ (M₀ x - M₀ (r x)) / 2
  let B : V × ℝ → ℝ := fun x ↦ (B₀ x + B₀ (r x)) / 2
  have hA : AnalyticAt ℝ A 0 := (hA₀.add hAr).div_const
  have hM : AnalyticAt ℝ M 0 := (hM₀.sub hMr).div_const
  have hB : AnalyticAt ℝ B 0 := (hB₀.add hBr).div_const
  have hMface : ∀ᶠ v : V in nhds 0, M (v, 0) = 0 := by
    filter_upwards [] with v
    simp [M, r]
  obtain ⟨Q, hQ, hQeq⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hM hMface
  refine ⟨A, fun x ↦ a x * Q x + B x, hA,
    (hmem.2.1.mul hQ).add hB, ?_⟩
  filter_upwards [hdecomp, hrT.eventually hdecomp, hfEven, haEven, hQeq] with
    x hx hxr hfx hax hqx
  change f (r x) = _ at hxr
  change f (r x) = f x at hfx
  change a (r x) = a x at hax
  have havg : f x = a x ^ 2 * A x + a x * x.2 * M x + x.2 ^ 2 * B x := by
    calc
      f x = (f x + f (r x)) / 2 := by rw [hfx]; ring
      _ = _ := by
        rw [hx, hxr, hax]
        dsimp only [A, M, B, r]
        ring
  rw [havg, hqx]
  ring

/-- Construct the one-face recovered decomposition from the actual two
fixed-locus jets and a passive-amplitude cancellation theorem. -/
theorem exists_analytic_oneFace_recovered_decomposition_of_amplitude_cancel
    {f a q : V × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (ha : AnalyticAt ℝ a 0)
    (hq : AnalyticAt ℝ q 0) (ha0 : a 0 = 0)
    (hsurj : Function.Surjective
      ((fderiv ℝ (fun x : V × ℝ ↦ x.2) 0).prod (fderiv ℝ a 0)))
    (hface : ∀ᶠ x in nhds (0 : V × ℝ), x.2 = 0 → a x = 0 →
      f x = 0 ∧ HasFDerivAt f (0 : V × ℝ →L[ℝ] ℝ) x)
    (hfEven : (fun x : V × ℝ ↦ f (x.1, -x.2)) =ᶠ[nhds 0] f)
    (haEven : (fun x : V × ℝ ↦ a (x.1, -x.2)) =ᶠ[nhds 0] a)
    (hraw : AnalyticPairSquareMembershipAt f a q 0)
    (hcancel : ∀ B : V × ℝ → ℝ, AnalyticAt ℝ B 0 →
      AnalyticPairSquareMembershipAt (fun x ↦ x.2 ^ 2 * B x) a q 0 →
        AnalyticPairSquareMembershipAt B a q 0) :
    ∃ A M F : V × ℝ → ℝ,
      AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ M 0 ∧ AnalyticAt ℝ F 0 ∧
        ∀ᶠ x in nhds 0,
          f x = a x ^ 2 * A x + x.2 ^ 2 * a x * q x * M x +
            x.2 ^ 2 * q x ^ 2 * F x := by
  have hfaceSquare : AnalyticPairSquareMembershipAt f a (fun x ↦ x.2) 0 :=
    analyticPairSquareMembershipAt_of_pair_submersion analyticAt_snd ha rfl ha0
      hsurj hf hface
  obtain ⟨A, B, hA, hB, hsplit⟩ :=
    hfaceSquare.exists_decomposition_without_cross_of_even_amplitude hfEven haEven
  obtain ⟨A₀, M₀, F₀, hA₀, hM₀, hF₀, hrawEq⟩ := hraw.toAnalyticData
  have hproduct : AnalyticPairSquareMembershipAt
      (fun x ↦ x.2 ^ 2 * B x) a q 0 := by
    apply analyticPairSquareMembershipAt_of_explicit_decomposition
      ((analyticAt_snd.pow 2).mul hB) ha hq (hA₀.sub hA) hM₀ hF₀
    filter_upwards [hsplit, hrawEq] with x hs hr
    have heq : a x ^ 2 * A x + x.2 ^ 2 * B x =
        a x ^ 2 * A₀ x + a x * q x * M₀ x + q x ^ 2 * F₀ x := hs.symm.trans hr
    change x.2 ^ 2 * B x =
      a x ^ 2 * (A₀ x - A x) + a x * q x * M₀ x + q x ^ 2 * F₀ x
    nlinarith only [heq]
  obtain ⟨BA, BM, BF, hBA, hBM, hBF, hBdecomp⟩ := (hcancel B hB hproduct).toAnalyticData
  refine ⟨fun x ↦ A x + x.2 ^ 2 * BA x, BM, BF,
    hA.add ((analyticAt_snd.pow 2).mul hBA), hBM, hBF, ?_⟩
  filter_upwards [hsplit, hBdecomp] with x hs hb
  rw [hs, hb]
  ring

/-- The one-face decomposition remains valid at a proper quadratic-GCD
collision, using its horizontal normal-crossing chart rather than an
unavailable rank-two normal chart. -/
theorem exists_analytic_oneFace_recovered_decomposition_of_horizontalNormalCrossing
    {f a q : V × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (ha : AnalyticAt ℝ a 0)
    (hq : AnalyticAt ℝ q 0) (ha0 : a 0 = 0)
    (hsurj : Function.Surjective
      ((fderiv ℝ (fun x : V × ℝ ↦ x.2) 0).prod (fderiv ℝ a 0)))
    (hface : ∀ᶠ x in nhds (0 : V × ℝ), x.2 = 0 → a x = 0 →
      f x = 0 ∧ HasFDerivAt f (0 : V × ℝ →L[ℝ] ℝ) x)
    (hfEven : (fun x : V × ℝ ↦ f (x.1, -x.2)) =ᶠ[nhds 0] f)
    (haEven : (fun x : V × ℝ ↦ a (x.1, -x.2)) =ᶠ[nhds 0] a)
    (hraw : AnalyticPairSquareMembershipAt f a q 0)
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      a q (fun x : V × ℝ ↦ x.2) (0 : V × ℝ))
    (hchart : AnalyticAt ℝ d.chart 0) :
    ∃ A M F : V × ℝ → ℝ,
      AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ M 0 ∧ AnalyticAt ℝ F 0 ∧
        ∀ᶠ x in nhds 0,
          f x = a x ^ 2 * A x + x.2 ^ 2 * a x * q x * M x +
            x.2 ^ 2 * q x ^ 2 * F x := by
  apply exists_analytic_oneFace_recovered_decomposition_of_amplitude_cancel
    hf ha hq ha0 hsurj hface hfEven haEven hraw
  intro B hB hproduct
  exact hproduct.cancel_horizontal_square_of_horizontalNormalCrossingChart d hchart hB

end

end ProofProject
