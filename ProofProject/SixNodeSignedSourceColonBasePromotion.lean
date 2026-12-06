module

public import ProofProject.SixNodeSignedSourceColonPromotion
public import ProofProject.SmoothFirstOrderDivision

@[expose] public section


/-!
# Base-value-preserving collision colon promotion

The reflection argument in `SixNodeSignedSourceColonPromotion` produces a
continuous coefficient of the signed-amplitude square. For the sign calculation one also needs its value on the zero section. Dividing
the odd coefficient `a(y) - a(-y)` once, rather than dividing the even
product `y (a(y) - a(-y))` twice, retains exactly that value: it is the
last-coordinate derivative of `a` at the base.

No root or factor coordinate is inverted here, so the statement applies
unchanged at tied collisions.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Reflection upgrades an explicit local `(y,z)` representation to an
exact `(y²,z)` representation while retaining the transverse coefficient
at the base.  The retained value is the signed-direction derivative of the
coefficient of `y` in the original representation. -/
theorem exists_continuousAt_even_span_pair_sq_promotion_with_transverse_base
    {p₀ : P} {b z a c : P × ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContinuousAt c (p₀, 0))
    (hmem : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z) :
    ∃ C B : P × ℝ → ℝ,
      ContinuousAt C (p₀, 0) ∧
      Continuous B ∧
      B (p₀, 0) = fderiv ℝ a (p₀, 0) (0, 1) ∧
      ∀ᶠ p in nhds (p₀, 0),
        b p = z p * C p + p.2 ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  let oddCoeff : P × ℝ → ℝ := fun p ↦ a p - a (reflect p)
  have hreflect : ContDiffAt ℝ ⊤ reflect (p₀, 0) := by
    dsimp [reflect]
    fun_prop
  have haReflect : ContDiffAt ℝ 2 (fun p ↦ a (reflect p)) (p₀, 0) := by
    have ha' : ContDiffAt ℝ 2 a (reflect (p₀, 0)) := by
      simpa [reflect] using ha
    exact ha'.comp (p₀, 0) (hreflect.of_le le_top)
  have hodd : ContDiffAt ℝ 2 oddCoeff (p₀, 0) :=
    ha.sub haReflect
  obtain ⟨g : P × ℝ → ℝ, hg, hgeq⟩ :=
    ProofProject.ContDiffAt.exists_contDiff_eventuallyEq hodd
  let H : P × ℝ → ℝ :=
    parameterizedFirstOrderHadamardCoefficient g
  have hHdiff : ContDiff ℝ 1 H :=
    contDiff_parameterizedFirstOrderHadamardCoefficient hg
  have hH : ContinuousAt H (p₀, 0) :=
    (ContDiff.continuous hHdiff).continuousAt
  have hinsert : Tendsto (fun p : P ↦ (p, (0 : ℝ)))
      (nhds p₀) (nhds (p₀, 0)) := by
    have hc : ContinuousAt (fun p : P ↦ (p, (0 : ℝ))) p₀ := by
      fun_prop
    exact hc.tendsto
  have hgeqFace := hinsert.eventually hgeq
  have hgFace : ∀ᶠ p in nhds p₀, g (p, 0) = 0 := by
    filter_upwards [hgeqFace] with p hp
    rw [hp]
    simp [oddCoeff, reflect]
  have hfst : Tendsto (fun p : P × ℝ ↦ p.1)
      (nhds (p₀, 0)) (nhds p₀) := continuousAt_fst
  have hgFace' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      g (p.1, 0) = 0 := hfst.eventually hgFace
  have hfactor : ∀ᶠ p in nhds (p₀, 0),
      oddCoeff p = p.2 * H p := by
    filter_upwards [hgeq, hgFace'] with p hp hface
    have htaylor := parameterized_eq_face_add_smul_firstOrderHadamard
      (f := g) (p := p.1) (a := p.2) (by
        intro t _ht
        exact hg.contDiffAt.of_le (by norm_num))
    rw [hface, zero_add] at htaylor
    simpa only [H, smul_eq_mul, hp] using htaylor
  let L : P × ℝ →L[ℝ] P × ℝ :=
    (ContinuousLinearMap.fst ℝ P ℝ).prod
      (-(ContinuousLinearMap.snd ℝ P ℝ))
  have hreflectF : HasFDerivAt reflect L (p₀, 0) := by
    dsimp [reflect, L]
    fun_prop
  have haF : HasFDerivAt a (fderiv ℝ a (p₀, 0)) (p₀, 0) :=
    (ha.differentiableAt (by norm_num)).hasFDerivAt
  have haReflectF : HasFDerivAt (fun p ↦ a (reflect p))
      ((fderiv ℝ a (p₀, 0)).comp L) (p₀, 0) := by
    have haF' : HasFDerivAt a (fderiv ℝ a (p₀, 0))
        (reflect (p₀, 0)) := by
      simpa [reflect] using haF
    exact haF'.comp (p₀, 0) hreflectF
  have hoddF : HasFDerivAt oddCoeff
      (fderiv ℝ a (p₀, 0) - (fderiv ℝ a (p₀, 0)).comp L)
      (p₀, 0) := by
    change HasFDerivAt (a - fun p ↦ a (reflect p)) _ _
    exact haF.sub haReflectF
  have hoddEval : fderiv ℝ oddCoeff (p₀, 0) (0, 1) =
      2 * fderiv ℝ a (p₀, 0) (0, 1) := by
    rw [hoddF.fderiv]
    simp [L]
    rw [show ((0 : P), (-1 : ℝ)) = -((0 : P), (1 : ℝ)) by
      ext <;> simp, map_neg]
    ring
  have hgDeriv : fderiv ℝ g (p₀, 0) =
      fderiv ℝ oddCoeff (p₀, 0) := by
    exact (hgeq.fderiv (𝕜 := ℝ)).eq_of_nhds
  have hHbase : H (p₀, 0) =
      2 * fderiv ℝ a (p₀, 0) (0, 1) := by
    rw [show H (p₀, 0) = fderiv ℝ g (p₀, 0) (0, 1) by
      simp [H]]
    rw [hgDeriv]
    exact hoddEval
  let C : P × ℝ → ℝ := fun p ↦
    (c p + c (reflect p)) / 2
  let B : P × ℝ → ℝ := fun p ↦ H p / 2
  have hcReflect : ContinuousAt (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hc' : ContinuousAt c (reflect (p₀, 0)) := by
      simpa [reflect] using hc
    exact hc'.comp_of_eq hreflect.continuousAt rfl
  have hC : ContinuousAt C (p₀, 0) :=
    (hc.add hcReflect).div_const 2
  have hB : Continuous B :=
    (ContDiff.continuous hHdiff).div_const 2
  have hBbase : B (p₀, 0) = fderiv ℝ a (p₀, 0) (0, 1) := by
    dsimp only [B]
    rw [hHbase]
    ring
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    simpa [reflect] using hreflect.continuousAt.tendsto
  have hmemReflect := hreflectT.eventually hmem
  refine ⟨C, B, hC, hB, hBbase, ?_⟩
  filter_upwards [hmem, hmemReflect, hbeven, hzeven, hfactor] with
      p hp hpReflect hbEven hzEven hpFactor
  have hpReflect' :
      b p = -p.2 * a (reflect p) + z p * c (reflect p) := by
    rw [show reflect p = (p.1, -p.2) by rfl] at hpReflect
    rw [hbEven, hzEven] at hpReflect
    simpa using hpReflect
  calc
    b p = ((p.2 * a p + z p * c p) +
          (-p.2 * a (reflect p) + z p * c (reflect p))) / 2 := by
      linarith [hp, hpReflect']
    _ = z p * C p + p.2 * oddCoeff p / 2 := by
      simp only [C, oddCoeff]
      ring
    _ = z p * C p + p.2 ^ 2 * B p := by
      rw [hpFactor]
      simp only [B]
      ring

/-- An even quadratic identity can be promoted directly from an arbitrary
reduced-colon representative.  The three quadratic coefficients are first
symmetrized.  In particular, evenness of the chosen coefficient `b` is not
an input: it follows from evenness of the actual function and its two normal
generators.  The odd symmetrization of `a` has the same last-coordinate
derivative at the base, so the transverse value is retained exactly. -/
theorem
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
    {p₀ : P} {F z s quad cross b a c : P × ℝ → ℝ}
    (hz : ContinuousAt z (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (hquad : ContinuousAt quad (p₀, 0))
    (hcross : ContinuousAt cross (p₀, 0))
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContinuousAt c (p₀, 0))
    (hz₀ : z (p₀, 0) = 0) (hs₀ : s (p₀, 0) = 0)
    (hsquare : ∀ᶠ p in nhds (p₀, 0),
      F p - z p =
        z p ^ 2 * quad p + z p * s p * cross p + s p ^ 2 * b p)
    (hcolon : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hFEven :
      (fun p : P × ℝ ↦ F (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] F)
    (hzEven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hsEven :
      (fun p : P × ℝ ↦ s (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] s) :
    ∃ R B : P × ℝ → ℝ,
      ContinuousAt R (p₀, 0) ∧
      Continuous B ∧
      R (p₀, 0) = 1 ∧
      B (p₀, 0) = fderiv ℝ a (p₀, 0) (0, 1) ∧
      ∀ᶠ p in nhds (p₀, 0),
        F p = z p * R p + p.2 ^ 2 * s p ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : ContDiffAt ℝ ⊤ reflect (p₀, 0) := by
    dsimp [reflect]
    fun_prop
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    simpa [reflect] using hreflect.continuousAt.tendsto
  let quadEven : P × ℝ → ℝ := fun p ↦
    (quad p + quad (reflect p)) / 2
  let crossEven : P × ℝ → ℝ := fun p ↦
    (cross p + cross (reflect p)) / 2
  let bEven : P × ℝ → ℝ := fun p ↦
    (b p + b (reflect p)) / 2
  let aOdd : P × ℝ → ℝ := fun p ↦
    (a p - a (reflect p)) / 2
  let cEven : P × ℝ → ℝ := fun p ↦
    (c p + c (reflect p)) / 2
  have hquadReflect :
      ContinuousAt (fun p ↦ quad (reflect p)) (p₀, 0) := by
    have hquad' : ContinuousAt quad (reflect (p₀, 0)) := by
      simpa [reflect] using hquad
    exact hquad'.comp_of_eq hreflect.continuousAt rfl
  have hcrossReflect :
      ContinuousAt (fun p ↦ cross (reflect p)) (p₀, 0) := by
    have hcross' : ContinuousAt cross (reflect (p₀, 0)) := by
      simpa [reflect] using hcross
    exact hcross'.comp_of_eq hreflect.continuousAt rfl
  have hcReflect :
      ContinuousAt (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hc' : ContinuousAt c (reflect (p₀, 0)) := by
      simpa [reflect] using hc
    exact hc'.comp_of_eq hreflect.continuousAt rfl
  have haReflect :
      ContDiffAt ℝ 2 (fun p ↦ a (reflect p)) (p₀, 0) := by
    have ha' : ContDiffAt ℝ 2 a (reflect (p₀, 0)) := by
      simpa [reflect] using ha
    exact ha'.comp (p₀, 0) (hreflect.of_le le_top)
  have hquadEven : ContinuousAt quadEven (p₀, 0) :=
    (hquad.add hquadReflect).div_const 2
  have hcrossEven : ContinuousAt crossEven (p₀, 0) :=
    (hcross.add hcrossReflect).div_const 2
  have haOdd : ContDiffAt ℝ 2 aOdd (p₀, 0) :=
    (ha.sub haReflect).div_const 2
  have hcEven : ContinuousAt cEven (p₀, 0) :=
    (hc.add hcReflect).div_const 2
  have hsquareReflect := hreflectT.eventually hsquare
  have hsquareEven : ∀ᶠ p in nhds (p₀, 0),
      F p - z p = z p ^ 2 * quadEven p +
        z p * s p * crossEven p + s p ^ 2 * bEven p := by
    filter_upwards [hsquare, hsquareReflect, hFEven, hzEven, hsEven] with
        p hp hpReflect hF hZ hS
    change F (reflect p) - z (reflect p) =
      z (reflect p) ^ 2 * quad (reflect p) +
        z (reflect p) * s (reflect p) * cross (reflect p) +
          s (reflect p) ^ 2 * b (reflect p) at hpReflect
    rw [show reflect p = (p.1, -p.2) by rfl, hF, hZ, hS] at hpReflect
    dsimp only [quadEven, crossEven, bEven]
    linarith
  have hcolonReflect := hreflectT.eventually hcolon
  have hcolonEven : ∀ᶠ p in nhds (p₀, 0),
      bEven p = p.2 * aOdd p + z p * cEven p := by
    filter_upwards [hcolon, hcolonReflect, hzEven] with
        p hp hpReflect hZ
    change b (reflect p) =
      (reflect p).2 * a (reflect p) + z (reflect p) * c (reflect p)
        at hpReflect
    rw [show reflect p = (p.1, -p.2) by rfl, hZ] at hpReflect
    dsimp only [bEven, aOdd, cEven, reflect]
    rw [hp, hpReflect]
    ring
  have hbEven :
      (fun p : P × ℝ ↦ bEven (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] bEven := by
    filter_upwards [] with p
    dsimp only [bEven, reflect]
    ring
  let L : P × ℝ →L[ℝ] P × ℝ :=
    (ContinuousLinearMap.fst ℝ P ℝ).prod
      (-(ContinuousLinearMap.snd ℝ P ℝ))
  have hreflectF : HasFDerivAt reflect L (p₀, 0) := by
    dsimp [reflect, L]
    fun_prop
  have haF : HasFDerivAt a (fderiv ℝ a (p₀, 0)) (p₀, 0) :=
    (ha.differentiableAt (by norm_num)).hasFDerivAt
  have haReflectF : HasFDerivAt (fun p ↦ a (reflect p))
      ((fderiv ℝ a (p₀, 0)).comp L) (p₀, 0) := by
    have haF' : HasFDerivAt a (fderiv ℝ a (p₀, 0))
        (reflect (p₀, 0)) := by
      simpa [reflect] using haF
    exact haF'.comp (p₀, 0) hreflectF
  have haOddF : HasFDerivAt aOdd
      ((2 : ℝ)⁻¹ •
        (fderiv ℝ a (p₀, 0) - (fderiv ℝ a (p₀, 0)).comp L))
      (p₀, 0) := by
    simpa [aOdd, div_eq_mul_inv] using
      (haF.sub haReflectF).mul_const (2 : ℝ)⁻¹
  have haOddEval : fderiv ℝ aOdd (p₀, 0) (0, 1) =
      fderiv ℝ a (p₀, 0) (0, 1) := by
    rw [haOddF.fderiv]
    simp [L]
    rw [show ((0 : P), (-1 : ℝ)) = -((0 : P), (1 : ℝ)) by
      ext <;> simp, map_neg]
    ring
  obtain ⟨C, B, hC, hB, hB₀, hbPromoted⟩ :=
    exists_continuousAt_even_span_pair_sq_promotion_with_transverse_base
      haOdd hcEven hcolonEven hbEven hzEven
  let R : P × ℝ → ℝ := fun p ↦
    1 + z p * quadEven p + s p * crossEven p + s p ^ 2 * C p
  have hR : ContinuousAt R (p₀, 0) :=
    ((continuousAt_const.add (hz.mul hquadEven)).add
      (hs.mul hcrossEven)).add ((hs.pow 2).mul hC)
  have hR₀ : R (p₀, 0) = 1 := by
    simp [R, hz₀, hs₀]
  refine ⟨R, B, hR, hB, hR₀, hB₀.trans haOddEval, ?_⟩
  filter_upwards [hsquareEven, hbPromoted] with p hp hpB
  rw [show F p = z p + z p ^ 2 * quadEven p +
      z p * s p * crossEven p + s p ^ 2 * bEven p by
    linarith, hpB]
  dsimp only [R]
  ring

end

end ProofProject
