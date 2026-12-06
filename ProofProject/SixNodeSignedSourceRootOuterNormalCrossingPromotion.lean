module

public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingDecomposition
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnDirectColon

@[expose] public section


/-!
# Promoting a normal-crossing square decomposition to the endpoint-gap colon

The horizontal normal-crossing chart makes the primary normal a scalar
submersion on the horizontal face.  This supplies the direct reduced colon
for the opposite-square coefficient.  Signed reflection then upgrades the
horizontal amplitude to its square, and endpoint recovery replaces that
square by the physical endpoint gap.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 8000000

variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A horizontal normal-crossing chart whose horizontal function is the
last raw coordinate supplies a normalized primary-normal direction tangent
to that horizontal face. -/
theorem HorizontalNormalCrossingChartData.exists_face_primary_fderiv_eq_one
    {primary opposite : V × ℝ → ℝ}
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      primary opposite (fun x : V × ℝ ↦ x.2) 0) :
    ∃ v : V, fderiv ℝ (fun p : V ↦ primary (p, 0)) 0 v = 1 := by
  let Coord := (((ℝ × ℝ) × ℝ) × ℝ) × ℝ
  let eZ : Coord := ((((0, 0), 0), 0), 1)
  let vFull : V × ℝ := d.chart'.symm eZ
  have hchartApply : d.chart' vFull = eZ :=
    d.chart'.apply_symm_apply eZ
  have hhderiv := d.chart_hasFDerivAt.fst.fst.fst.snd
  have hzderiv := d.chart_hasFDerivAt.snd
  have hhorizontalGerm :
      (fun x : V × ℝ ↦ x.2) =ᶠ[nhds 0]
        (fun x ↦ (d.chart x).1.1.1.2) := d.horizontal_eq
  have hprimaryGerm : primary =ᶠ[nhds 0]
      (fun x ↦ (d.chart x).2) := d.primary_eq
  have hhorizontalEq :
      fderiv ℝ (fun x : V × ℝ ↦ x.2) 0 =
        fderiv ℝ (fun x ↦ (d.chart x).1.1.1.2) 0 :=
    hhorizontalGerm.fderiv_eq
  have hprimaryEq : fderiv ℝ primary 0 =
      fderiv ℝ (fun x ↦ (d.chart x).2) 0 :=
    hprimaryGerm.fderiv_eq
  have hsndDeriv :
      fderiv ℝ (fun x : V × ℝ ↦ x.2) 0 =
        ContinuousLinearMap.snd ℝ V ℝ :=
    (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.fderiv
  have hvSecond : vFull.2 = 0 := by
    have happ := congrArg (fun L : (V × ℝ) →L[ℝ] ℝ ↦ L vFull)
      hhorizontalEq
    rw [hsndDeriv, hhderiv.fderiv] at happ
    simpa [hchartApply] using happ
  have hvPrimary : fderiv ℝ primary 0 vFull = 1 := by
    have happ := congrArg (fun L : (V × ℝ) →L[ℝ] ℝ ↦ L vFull)
      hprimaryEq
    rw [hzderiv.fderiv] at happ
    change fderiv ℝ primary 0 vFull = (d.chart' vFull).2 at happ
    rw [hchartApply] at happ
    exact happ
  refine ⟨vFull.1, ?_⟩
  rw [fderiv_horizontalFace_apply]
  · have hvFull : (vFull.1, (0 : ℝ)) = vFull :=
      Prod.ext rfl hvSecond.symm
    rw [hvFull]
    exact hvPrimary
  · exact hzderiv.differentiableAt.congr_of_eventuallyEq hprimaryGerm

/-- Smooth square decomposition plus horizontal-face vanishing, in a
normal-crossing chart, promotes to the physical endpoint-gap colon. -/
theorem
    exists_continuousAt_primary_endpointGap_promotion_of_normalCrossing_decomposition
    {q z s L quad cross residual gap unit : V × ℝ → ℝ}
    (d : HorizontalNormalCrossingChartData (P := ℝ)
      z s (fun x : V × ℝ ↦ x.2) 0)
    (hL : ContinuousAt L 0)
    (hz : ContDiffAt ℝ 4 z 0)
    (hs : ContinuousAt s 0)
    (hquad : ContinuousAt quad 0)
    (hcross : ContinuousAt cross 0)
    (hresidual : ContDiffAt ℝ 4 residual 0)
    (hsquare : ∀ᶠ p in nhds 0,
      q p = z p * L p + z p ^ 2 * quad p +
        z p * s p * cross p + s p ^ 2 * residual p)
    (hface : ∀ᶠ p in nhds 0,
      p.2 = 0 → z p = 0 → residual p = 0)
    (hqEven : (fun p : V × ℝ ↦ q (p.1, -p.2)) =ᶠ[nhds 0] q)
    (hzEven : (fun p : V × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds 0] z)
    (hsEven : (fun p : V × ℝ ↦ s (p.1, -p.2)) =ᶠ[nhds 0] s)
    (hunit : ContinuousAt unit 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = unit p * gap p) :
    ∃ A B : V × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧ A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        q p = z p * A p + gap p * s p ^ 2 * B p := by
  let reflect : V × ℝ → V × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : ContDiffAt ℝ ⊤ reflect 0 := by
    dsimp only [reflect]
    fun_prop
  have hreflect₀ : reflect 0 = 0 := by simp [reflect]
  have hreflectT : Tendsto reflect (nhds 0) (nhds 0) := by
    simpa only [hreflect₀] using hreflect.continuousAt.tendsto
  let A₀ : V × ℝ → ℝ := fun p ↦
    L p + z p * quad p + s p * cross p
  have hA₀ : ContinuousAt A₀ 0 :=
    (hL.add (hz.continuousAt.mul hquad)).add (hs.mul hcross)
  have hjet : ∀ᶠ p in nhds 0,
      q p = z p * A₀ p + s p ^ 2 * residual p := by
    filter_upwards [hsquare] with p hp
    rw [hp]
    dsimp only [A₀]
    ring
  let Asym : V × ℝ → ℝ := fun p ↦
    (A₀ p + A₀ (reflect p)) / 2
  let bsym : V × ℝ → ℝ := fun p ↦
    (residual p + residual (reflect p)) / 2
  have hA₀Reflect : ContinuousAt (fun p ↦ A₀ (reflect p)) 0 := by
    have hout : ContinuousAt A₀ (reflect 0) := by
      rw [hreflect₀]
      exact hA₀
    exact hout.comp_of_eq hreflect.continuousAt rfl
  have hAsym : ContinuousAt Asym 0 :=
    (hA₀.add hA₀Reflect).div_const 2
  have hresidualReflect : ContDiffAt ℝ 4
      (fun p ↦ residual (reflect p)) 0 := by
    have hout : ContDiffAt ℝ 4 residual (reflect 0) := by
      rw [hreflect₀]
      exact hresidual
    exact hout.comp 0 (hreflect.of_le (by norm_num))
  have hbsym : ContDiffAt ℝ 4 bsym 0 :=
    (hresidual.add hresidualReflect).div_const 2
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds 0,
      q p = z p * Asym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by rw [hqE]; ring
      _ = ((z p * A₀ p + s p ^ 2 * residual p) +
          (z (reflect p) * A₀ (reflect p) +
            s (reflect p) ^ 2 * residual (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Asym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp only [Asym, bsym]
        ring
  have hbsymEven :
      (fun p : V × ℝ ↦ bsym (p.1, -p.2)) =ᶠ[nhds 0] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  let face : V → V × ℝ := fun p ↦ (p, 0)
  have hfaceT : Tendsto face (nhds 0) (nhds 0) := by
    have hc : ContinuousAt face 0 := by
      dsimp only [face]
      fun_prop
    exact hc.tendsto
  have hface' := hfaceT.eventually hface
  have hbsymFace : ∀ᶠ p in nhds 0,
      z (p, 0) = 0 → bsym (p, 0) = 0 := by
    filter_upwards [hface'] with p hp
    intro hz0
    have hb0 := hp rfl hz0
    simpa [bsym, reflect] using hb0
  have hz0 : z 0 = 0 := by
    have h := d.primary_eq.self_of_nhds
    rw [h, d.chart_base]
    rfl
  obtain ⟨v, hv⟩ := d.exists_face_primary_fderiv_eq_one
  obtain ⟨colonAmp, colonPrimary, hcolonAmp, hcolonPrimary, hcolon⟩ :=
    exists_reducedColon_of_face_scalar_submersion
      hbsym hz hz0 hv hbsymFace
  obtain ⟨C, B, hC, hB, hbPromoted⟩ :=
    exists_continuousAt_even_span_pair_recovery_promotion
      hcolonAmp hcolonPrimary.continuousAt hunit hcolon
        hbsymEven hzEven hrecovery
  let A : V × ℝ → ℝ := fun p ↦ Asym p + s p ^ 2 * C p
  have hA : ContinuousAt A 0 :=
    hAsym.add ((hs.pow 2).mul hC)
  have hs0 : s 0 = 0 := by
    have h := d.opposite_eq.self_of_nhds
    rw [h, d.chart_base, hz0]
    simp
  have hA₀zero : A₀ 0 = L 0 := by
    simp [A₀, hz0, hs0]
  have hAsymZero : Asym 0 = L 0 := by
    simp [Asym, hreflect₀, hA₀zero]
  have hAzero : A 0 = L 0 := by
    simp [A, hAsymZero, hs0]
  refine ⟨A, B, hA, hB, hAzero, ?_⟩
  filter_upwards [hjetSym, hbPromoted] with p hp hpromote
  rw [hp, hpromote]
  dsimp only [A]
  ring

end

end ProofProject
