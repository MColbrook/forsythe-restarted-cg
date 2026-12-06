module

public import ProofProject.AnalyticSeparateEvenSignedSquareCoefficients
public import ProofProject.AnalyticPairSquareOneEvenRecovery
public import ProofProject.AnalyticPairSubmersionSquareDivision
public import ProofProject.AnalyticHorizontalNormalCrossingAmplitudeCancellation

@[expose] public section


/-!
# A fixed-union square at a horizontal normal crossing

Let `p,y` be two signed amplitudes and let `s,z` be moving analytic
normals.  The fixed union has ideal `(p*s,y*z)`.  This file proves the
local algebra needed at the quadratic-GCD incidence: separate evenness,
three branchwise zero jets, the moving-normal square `(s,z)^2`, and a
horizontal normal-crossing chart imply membership in `(p*s,y*z)^2`.

The proof is constructive.  First write `f = p^2 F + y^2 G`.  The
`(s,y)` and `(p,z)` branch jets give

`F = s^2 A + y^2 F₁`,  `G = z^2 C + p^2 G₁`.

The remaining coefficient `H = F₁ + G₁` satisfies
`p^2 y^2 H ∈ (s,z)^2`; passive-amplitude cancellation across the normal
crossing gives `H ∈ (s,z)^2`.  Substitution then gives the desired fixed
union square.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem analyticPairSquareMembershipAt_of_explicit_fixedUnion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z s quad cross opposite : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hz : AnalyticAt ℝ z x₀)
    (hs : AnalyticAt ℝ s x₀)
    (hquad : AnalyticAt ℝ quad x₀)
    (hcross : AnalyticAt ℝ cross x₀)
    (hopposite : AnalyticAt ℝ opposite x₀)
    (hdecomp : ∀ᶠ x in nhds x₀,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * opposite x) :
    AnalyticPairSquareMembershipAt f z s x₀ := by
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun x₀ quad hquad,
    analyticGermOfFun x₀ cross hcross,
    analyticGermOfFun x₀ opposite hopposite, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp] with x hx
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hx

/-- Membership in the square of a two-generated analytic ideal is
unchanged when the two generators are interchanged. -/
theorem AnalyticPairSquareMembershipAt.swap_generators
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z s : E → ℝ} {x₀ : E}
    (h : AnalyticPairSquareMembershipAt f z s x₀) :
    AnalyticPairSquareMembershipAt f s z x₀ := by
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    h.toAnalyticData
  apply analyticPairSquareMembershipAt_of_explicit_fixedUnion
      h.1 h.2.2.1 h.2.1 hopposite hcross hquad
  filter_upwards [hdecomp] with x hx
  rw [hx]
  ring

/-- If the old generators are analytic multiples of two new generators,
membership in the old pair square implies membership in the new one.  No
unit or nonvanishing assumption is needed in this direction. -/
theorem AnalyticPairSquareMembershipAt.of_generator_multiples
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f z s z' s' u v : E → ℝ} {x₀ : E}
    (h : AnalyticPairSquareMembershipAt f z s x₀)
    (hz' : AnalyticAt ℝ z' x₀) (hs' : AnalyticAt ℝ s' x₀)
    (hu : AnalyticAt ℝ u x₀) (hv : AnalyticAt ℝ v x₀)
    (hzEq : z =ᶠ[nhds x₀] fun x ↦ u x * z' x)
    (hsEq : s =ᶠ[nhds x₀] fun x ↦ v x * s' x) :
    AnalyticPairSquareMembershipAt f z' s' x₀ := by
  obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
    h.toAnalyticData
  let newQuad : E → ℝ := fun x ↦ u x ^ 2 * quad x
  let newCross : E → ℝ := fun x ↦ u x * v x * cross x
  let newOpposite : E → ℝ := fun x ↦ v x ^ 2 * opposite x
  have hnewQuad : AnalyticAt ℝ newQuad x₀ := (hu.pow 2).mul hquad
  have hnewCross : AnalyticAt ℝ newCross x₀ :=
    (hu.mul hv).mul hcross
  have hnewOpposite : AnalyticAt ℝ newOpposite x₀ :=
    (hv.pow 2).mul hopposite
  apply analyticPairSquareMembershipAt_of_explicit_fixedUnion
      h.1 hz' hs' hnewQuad hnewCross hnewOpposite
  filter_upwards [hdecomp, hzEq, hsEq] with x hx hzMul hsMul
  rw [hx, hzMul, hsMul]
  dsimp only [newQuad, newCross, newOpposite]
  ring

/-- Fixed-union square division at the quadratic-GCD horizontal normal
crossing.  The vectors `vS` and `vZ` are normalized retained directions
for the two moving normals. -/
theorem
    analyticPairSquareMembershipAt_fixedUnion_of_horizontalNormalCrossing
    {f s z : ((V × ℝ) × ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hs : AnalyticAt ℝ s 0) (hz : AnalyticAt ℝ z 0)
    (hs0 : s 0 = 0) (hz0 : z 0 = 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hsSecond : (fun x ↦ s (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] s)
    (hzFirst : (fun x ↦ z (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] z)
    (hfacePY : ∀ᶠ v : V in nhds 0, f ((v, 0), 0) = 0)
    (hfaceSY : ∀ᶠ x in nhds (0 : (V × ℝ) × ℝ),
      s x = 0 → x.2 = 0 → f x = 0 ∧ fderiv ℝ f x = 0)
    (hfacePZ : ∀ᶠ x in nhds (0 : (V × ℝ) × ℝ),
      x.1.2 = 0 → z x = 0 → f x = 0 ∧ fderiv ℝ f x = 0)
    (vS vZ : (V × ℝ) × ℝ)
    (hs_vS : fderiv ℝ s 0 vS = 1)
    (hs_eY : fderiv ℝ s 0 (((0 : V), 0), 1) = 0)
    (hz_vZ : fderiv ℝ z 0 vZ = 1)
    (hz_eP : fderiv ℝ z 0 (((0 : V), 1), 0) = 0)
    (hp_vS : vS.1.2 = 0) (hy_vS : vS.2 = 0)
    (hp_vZ : vZ.1.2 = 0) (hy_vZ : vZ.2 = 0)
    (hraw : AnalyticPairSquareMembershipAt f s z 0)
    (d : HorizontalNormalCrossingChartData
      (E := ((V × ℝ) × ℝ)) (P := ℝ)
      s z (fun x : (V × ℝ) × ℝ ↦ x.2) 0)
    (hchart : AnalyticAt ℝ d.chart 0)
    (hpCoordinate : ∀ᶠ x in nhds (0 : (V × ℝ) × ℝ),
      (d.chart x).1.1.1.1 = x.1.2) :
    AnalyticPairSquareMembershipAt f
      (fun x ↦ x.1.2 * s x) (fun x ↦ x.2 * z x) 0 := by
  let Raw := (V × ℝ) × ℝ
  let pL : Raw →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ V ℝ).comp
      (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let yL : Raw →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × ℝ) ℝ
  let eP : Raw := (((0 : V), 1), 0)
  let eY : Raw := (((0 : V), 0), 1)
  have hpL_apply (x : Raw) : pL x = x.1.2 := by rfl
  have hyL_apply (x : Raw) : yL x = x.2 := by rfl
  have hpA : AnalyticAt ℝ (pL : Raw → ℝ) 0 := pL.analyticAt 0
  have hyA : AnalyticAt ℝ (yL : Raw → ℝ) 0 := yL.analyticAt 0
  have hp0 : pL (0 : Raw) = 0 := map_zero pL
  have hy0 : yL (0 : Raw) = 0 := map_zero yL

  obtain ⟨F, G, hF, hG, hsplit, hFEvenY, hGEvenP⟩ :=
    exists_analyticAt_signedSquares_with_cross_even_coefficients
      hf hfFirst hfSecond hfacePY

  let pSqF : Raw → ℝ := fun x ↦ pL x ^ 2 * F x
  let ySqG : Raw → ℝ := fun x ↦ yL x ^ 2 * G x
  have hpSqF : AnalyticAt ℝ pSqF 0 := (hpA.pow 2).mul hF
  have hySqG : AnalyticAt ℝ ySqG 0 := (hyA.pow 2).mul hG
  have hpSqFEq : pSqF =ᶠ[nhds 0] fun x ↦ f x - ySqG x := by
    filter_upwards [hsplit] with x hx
    dsimp only [pSqF, ySqG]
    rw [hpL_apply, hyL_apply]
    rw [hx]
    ring
  have hySqGEq : ySqG =ᶠ[nhds 0] fun x ↦ f x - pSqF x := by
    filter_upwards [hsplit] with x hx
    dsimp only [pSqF, ySqG]
    rw [hpL_apply, hyL_apply]
    rw [hx]
    ring
  have hpSqFDerivEq : fderiv ℝ pSqF =ᶠ[nhds (0 : Raw)]
      fderiv ℝ (fun x : Raw ↦ f x - ySqG x) := hpSqFEq.fderiv
  have hySqGDerivEq : fderiv ℝ ySqG =ᶠ[nhds (0 : Raw)]
      fderiv ℝ (fun x : Raw ↦ f x - pSqF x) := hySqGEq.fderiv
  have hfAround : ∀ᶠ x in nhds (0 : Raw), DifferentiableAt ℝ f x :=
    hf.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hFAround : ∀ᶠ x in nhds (0 : Raw), DifferentiableAt ℝ F x :=
    hF.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hGAround : ∀ᶠ x in nhds (0 : Raw), DifferentiableAt ℝ G x :=
    hG.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hpSqFAround : ∀ᶠ x in nhds (0 : Raw),
      DifferentiableAt ℝ pSqF x :=
    hpSqF.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hySqGAround : ∀ᶠ x in nhds (0 : Raw),
      DifferentiableAt ℝ ySqG x :=
    hySqG.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt

  have hpSqFJet : ∀ᶠ x in nhds (0 : Raw),
      s x = 0 → yL x = 0 →
        pSqF x = 0 ∧ fderiv ℝ pSqF x = 0 := by
    filter_upwards [hfaceSY, hpSqFEq, hpSqFDerivEq, hfAround,
      hGAround, hySqGAround] with x hface heq hdeq hfd hGd hyGd
    intro hsx hyx
    have hyx' : x.2 = 0 := by rw [← hyL_apply]; exact hyx
    have hj := hface hsx hyx'
    have hySqGValue : ySqG x = 0 := by simp [ySqG, hyx]
    have hySqGDeriv : fderiv ℝ ySqG x = 0 := by
      have hderiv := ((yL.hasFDerivAt.pow 2).mul hGd.hasFDerivAt).fderiv
      change fderiv ℝ ((fun q : Raw ↦ yL q ^ 2) * G) x = 0
      rw [hderiv]
      simp [hyx]
    constructor
    · rw [heq, hj.1, hySqGValue, sub_zero]
    · rw [hdeq, fderiv_fun_sub hfd hyGd, hj.2, hySqGDeriv, sub_zero]
  have hySqGJet : ∀ᶠ x in nhds (0 : Raw),
      z x = 0 → pL x = 0 →
        ySqG x = 0 ∧ fderiv ℝ ySqG x = 0 := by
    filter_upwards [hfacePZ, hySqGEq, hySqGDerivEq, hfAround,
      hFAround, hpSqFAround] with x hface heq hdeq hfd hFd hpFd
    intro hzx hpx
    have hpx' : x.1.2 = 0 := by rw [← hpL_apply]; exact hpx
    have hj := hface hpx' hzx
    have hpSqFValue : pSqF x = 0 := by simp [pSqF, hpx]
    have hpSqFDeriv : fderiv ℝ pSqF x = 0 := by
      have hderiv := ((pL.hasFDerivAt.pow 2).mul hFd.hasFDerivAt).fderiv
      change fderiv ℝ ((fun q : Raw ↦ pL q ^ 2) * F) x = 0
      rw [hderiv]
      simp [hpx]
    constructor
    · rw [heq, hj.1, hpSqFValue, sub_zero]
    · rw [hdeq, fderiv_fun_sub hfd hpFd, hj.2, hpSqFDeriv, sub_zero]

  have hFJet : ∀ᶠ x in nhds (0 : Raw),
      s x = 0 → yL x = 0 → F x = 0 ∧ fderiv ℝ F x = 0 := by
    apply eventually_corner_jet_of_pair_submersion_sq_linear_amplitude
      pL hs.contDiffAt hyA.contDiffAt hs0 hy0
        hs_vS hs_eY
        (by rw [yL.hasFDerivAt.fderiv]; change yL vS = 0; exact hy_vS)
        (by rw [yL.hasFDerivAt.fderiv]; change yL eY = 1; rfl)
        (by change pL vS = 0; exact hp_vS)
        (by change pL eY = 0; rfl)
        (by change pL eP = 1; rfl)
        hF.contDiffAt
    simpa only [pSqF] using hpSqFJet
  have hGJet : ∀ᶠ x in nhds (0 : Raw),
      z x = 0 → pL x = 0 → G x = 0 ∧ fderiv ℝ G x = 0 := by
    apply eventually_corner_jet_of_pair_submersion_sq_linear_amplitude
      yL hz.contDiffAt hpA.contDiffAt hz0 hp0
        hz_vZ hz_eP
        (by rw [pL.hasFDerivAt.fderiv]; change pL vZ = 0; exact hp_vZ)
        (by rw [pL.hasFDerivAt.fderiv]; change pL eP = 1; rfl)
        (by change yL vZ = 0; exact hy_vZ)
        (by change yL eP = 0; rfl)
        (by change yL eY = 1; rfl)
        hG.contDiffAt
    simpa only [ySqG] using hySqGJet

  have hsurjYS : Function.Surjective
      ((fderiv ℝ (yL : Raw → ℝ) 0).prod (fderiv ℝ s 0)) := by
    rintro ⟨a, b⟩
    refine ⟨a • eY + b • vS, ?_⟩
    apply Prod.ext
    · change (fderiv ℝ (yL : Raw → ℝ) 0) (a • eY + b • vS) = a
      rw [yL.hasFDerivAt.fderiv, map_add, map_smul, map_smul]
      change a * 1 + b * vS.2 = a
      rw [hy_vS]
      ring
    · change (fderiv ℝ s 0) (a • eY + b • vS) = b
      rw [map_add, map_smul, map_smul, hs_eY, hs_vS]
      ring
  have hsurjPZ : Function.Surjective
      ((fderiv ℝ (pL : Raw → ℝ) 0).prod (fderiv ℝ z 0)) := by
    rintro ⟨a, b⟩
    refine ⟨a • eP + b • vZ, ?_⟩
    apply Prod.ext
    · change (fderiv ℝ (pL : Raw → ℝ) 0) (a • eP + b • vZ) = a
      rw [pL.hasFDerivAt.fderiv, map_add, map_smul, map_smul]
      change a * 1 + b * vZ.1.2 = a
      rw [hp_vZ]
      ring
    · change (fderiv ℝ z 0) (a • eP + b • vZ) = b
      rw [map_add, map_smul, map_smul, hz_eP, hz_vZ]
      ring

  have hFZero : ∀ᶠ x in nhds (0 : Raw),
      yL x = 0 → s x = 0 →
        F x = 0 ∧ HasFDerivAt F (0 : Raw →L[ℝ] ℝ) x := by
    filter_upwards [hFJet, hFAround] with x hx hdiff
    intro hyx hsx
    obtain ⟨hv, hd⟩ := hx hsx hyx
    exact ⟨hv, by simpa only [hd] using hdiff.hasFDerivAt⟩
  have hGZero : ∀ᶠ x in nhds (0 : Raw),
      pL x = 0 → z x = 0 →
        G x = 0 ∧ HasFDerivAt G (0 : Raw →L[ℝ] ℝ) x := by
    filter_upwards [hGJet, hGAround] with x hx hdiff
    intro hpx hzx
    obtain ⟨hv, hd⟩ := hx hzx hpx
    exact ⟨hv, by simpa only [hd] using hdiff.hasFDerivAt⟩
  have hFSquare : AnalyticPairSquareMembershipAt F s yL 0 := by
    exact analyticPairSquareMembershipAt_of_pair_submersion
      hyA hs hy0 hs0 hsurjYS hF hFZero
  have hGSquare : AnalyticPairSquareMembershipAt G z pL 0 := by
    exact analyticPairSquareMembershipAt_of_pair_submersion
      hpA hz hp0 hz0 hsurjPZ hG hGZero

  obtain ⟨A, F₁, hA, hF₁, hFdec⟩ :=
    hFSquare.exists_decomposition_without_cross_of_even_last
      hFEvenY hsSecond
  obtain ⟨C, G₁, hC, hG₁, hGdec⟩ :=
    hGSquare.exists_decomposition_without_cross_of_even_first
      hGEvenP hzFirst
  let H : Raw → ℝ := fun x ↦ F₁ x + G₁ x
  have hH : AnalyticAt ℝ H 0 := hF₁.add hG₁
  have hmain : ∀ᶠ x in nhds (0 : Raw),
      f x = pL x ^ 2 * s x ^ 2 * A x +
        yL x ^ 2 * z x ^ 2 * C x +
        pL x ^ 2 * yL x ^ 2 * H x := by
    filter_upwards [hsplit, hFdec, hGdec] with x hf0 hfd hgd
    rw [hf0, hfd, hgd]
    dsimp only [H]
    rw [hpL_apply, hyL_apply]
    ring

  obtain ⟨rawA, rawCross, rawC, hrawA, hrawCross, hrawC, hrawDec⟩ :=
    hraw.toAnalyticData
  let productH : Raw → ℝ := fun x ↦ pL x ^ 2 * yL x ^ 2 * H x
  let productHA : Raw → ℝ := fun x ↦ rawA x - pL x ^ 2 * A x
  let productHC : Raw → ℝ := fun x ↦ rawC x - yL x ^ 2 * C x
  have hproductH : AnalyticAt ℝ productH 0 :=
    ((hpA.pow 2).mul (hyA.pow 2)).mul hH
  have hproductHA : AnalyticAt ℝ productHA 0 :=
    hrawA.sub ((hpA.pow 2).mul hA)
  have hproductHC : AnalyticAt ℝ productHC 0 :=
    hrawC.sub ((hyA.pow 2).mul hC)
  have hproductHDec : ∀ᶠ x in nhds (0 : Raw),
      productH x = s x ^ 2 * productHA x +
        s x * z x * rawCross x + z x ^ 2 * productHC x := by
    filter_upwards [hmain, hrawDec] with x hm hr
    dsimp only [productH, productHA, productHC]
    change f x = pL x ^ 2 * s x ^ 2 * A x +
      yL x ^ 2 * z x ^ 2 * C x + pL x ^ 2 * yL x ^ 2 * H x at hm
    change f x = s x ^ 2 * rawA x + s x * z x * rawCross x +
      z x ^ 2 * rawC x at hr
    rw [hm] at hr
    ring_nf at hr ⊢
    linarith
  have hproductHSquare : AnalyticPairSquareMembershipAt productH s z 0 :=
    analyticPairSquareMembershipAt_of_explicit_fixedUnion
      hproductH hs hz hproductHA hrawCross hproductHC hproductHDec
  have hHSquare : AnalyticPairSquareMembershipAt H s z 0 := by
    apply hproductHSquare.cancel_signed_amplitude_product_of_horizontalNormalCrossingChart
      d hchart hpCoordinate hH
  obtain ⟨HA, HC, HZ, hHA, hHC, hHZ, hHdec⟩ :=
    hHSquare.toAnalyticData

  let fixedA : Raw → ℝ := fun x ↦ A x + yL x ^ 2 * HA x
  let fixedCross : Raw → ℝ := fun x ↦ pL x * yL x * HC x
  let fixedZ : Raw → ℝ := fun x ↦ C x + pL x ^ 2 * HZ x
  have hfixedA : AnalyticAt ℝ fixedA 0 :=
    hA.add ((hyA.pow 2).mul hHA)
  have hfixedCross : AnalyticAt ℝ fixedCross 0 :=
    (hpA.mul hyA).mul hHC
  have hfixedZ : AnalyticAt ℝ fixedZ 0 :=
    hC.add ((hpA.pow 2).mul hHZ)
  have hfixedDec : ∀ᶠ x in nhds (0 : Raw),
      f x = (pL x * s x) ^ 2 * fixedA x +
        (pL x * s x) * (yL x * z x) * fixedCross x +
        (yL x * z x) ^ 2 * fixedZ x := by
    filter_upwards [hmain, hHdec] with x hm hh
    rw [hm, hh]
    dsimp only [fixedA, fixedCross, fixedZ]
    ring
  have hresult :=
    analyticPairSquareMembershipAt_of_explicit_fixedUnion
      hf ((hpA.mul hs)) (hyA.mul hz)
        hfixedA hfixedCross hfixedZ hfixedDec
  have hpGenerator : (pL : Raw → ℝ) * s =
      (fun x : Raw ↦ x.1.2 * s x) := by
    funext x
    change pL x * s x = x.1.2 * s x
    rw [hpL_apply]
  have hyGenerator : (yL : Raw → ℝ) * z =
      (fun x : Raw ↦ x.2 * z x) := by
    funext x
    change yL x * z x = x.2 * z x
    rw [hyL_apply]
  rw [hpGenerator, hyGenerator] at hresult
  exact hresult

end

end ProofProject
