module

public import ProofProject.HopfShootingLinearization
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section


/-!
# Finite-dimensional invertibility criterion for Hopf shooting

The zero-amplitude shooting derivative has a universal block form.  Its two
parameter columns must be transverse to the range of `R-I`, while the two
gauges must separate the kernel of `R-I`.  These two exact linear conditions
are sufficient for invertibility and isolate all remaining spectral work.
-/

namespace ProofProject

noncomputable section

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Universal block map of a two-parameter, two-gauge shooting derivative. -/
def hopfShootingBlockLinearMap
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    HopfShootingUnknown E →L[ℝ] HopfShootingTarget E :=
  let fstL : HopfShootingUnknown E →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) E
  let sndL : HopfShootingUnknown E →L[ℝ] E :=
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) E
  (K.comp fstL + (R - 1).comp sndL).prod
    ((ℓ₁.comp sndL).prod (ℓ₂.comp sndL))

@[simp] theorem hopfShootingBlockLinearMap_apply
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (x : HopfShootingUnknown E) :
    hopfShootingBlockLinearMap R K ℓ₁ ℓ₂ x =
      (K x.1 + (R - 1) x.2, (ℓ₁ x.2, ℓ₂ x.2)) := by
  rfl

/-- Transversality of the two parameter columns modulo the range of `R-I`. -/
def HopfParameterColumnsTransverse
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E) : Prop :=
  ∀ p : ℝ × ℝ,
    K p ∈ LinearMap.range (R - 1).toLinearMap → p = 0

/-- The gauges separate the fixed space of the return derivative. -/
def HopfGaugesSeparateFixedSpace
    (R : E →L[ℝ] E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) : Prop :=
  ∀ z : E, (R - 1) z = 0 → ℓ₁ z = 0 → ℓ₂ z = 0 → z = 0

theorem hopfShootingBlockLinearMap_injective
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (hK : HopfParameterColumnsTransverse R K)
    (hℓ : HopfGaugesSeparateFixedSpace R ℓ₁ ℓ₂) :
    Function.Injective (hopfShootingBlockLinearMap R K ℓ₁ ℓ₂) := by
  let L := hopfShootingBlockLinearMap R K ℓ₁ ℓ₂
  have hker : ∀ x, L x = 0 → x = 0 := by
    intro x hx
    have hfirst := congrArg Prod.fst hx
    have hgauges := congrArg Prod.snd hx
    change K x.1 + (R - 1) x.2 = 0 at hfirst
    change (ℓ₁ x.2, ℓ₂ x.2) = 0 at hgauges
    have hKrange : K x.1 ∈ LinearMap.range (R - 1).toLinearMap := by
      refine ⟨-x.2, ?_⟩
      change (R - 1) (-x.2) = K x.1
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hfirst).symm
    have hxfirst : x.1 = 0 := hK x.1 hKrange
    have hRzero : (R - 1) x.2 = 0 := by
      rw [hxfirst, map_zero, zero_add] at hfirst
      exact hfirst
    have hℓone : ℓ₁ x.2 = 0 := congrArg Prod.fst hgauges
    have hℓtwo : ℓ₂ x.2 = 0 := congrArg Prod.snd hgauges
    have hxsecond : x.2 = 0 := hℓ x.2 hRzero hℓone hℓtwo
    exact Prod.ext hxfirst hxsecond
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hxy, sub_self]

/-- Because source and target differ only by commuting two finite-dimensional
product factors, injectivity of the shooting block implies bijectivity and
hence a continuous linear inverse. -/
theorem hopfShootingBlockLinearMap_isInvertible
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (hK : HopfParameterColumnsTransverse R K)
    (hℓ : HopfGaugesSeparateFixedSpace R ℓ₁ ℓ₂) :
    (hopfShootingBlockLinearMap R K ℓ₁ ℓ₂).IsInvertible := by
  let L := hopfShootingBlockLinearMap R K ℓ₁ ℓ₂
  let swap : HopfShootingTarget E ≃L[ℝ] HopfShootingUnknown E :=
    ContinuousLinearEquiv.prodComm ℝ E (ℝ × ℝ)
  let T : HopfShootingUnknown E →L[ℝ] HopfShootingUnknown E :=
    (swap : HopfShootingTarget E →L[ℝ] HopfShootingUnknown E) ∘L L
  have hLinj : Function.Injective L :=
    hopfShootingBlockLinearMap_injective R K ℓ₁ ℓ₂ hK hℓ
  have hTinj : Function.Injective T := swap.injective.comp hLinj
  have hTsurj : Function.Surjective T :=
    T.toLinearMap.surjective_of_injective hTinj
  have hLsurj : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := hTsurj (swap y)
    refine ⟨x, swap.injective ?_⟩
    simpa [T] using hx
  let e : HopfShootingUnknown E ≃L[ℝ] HopfShootingTarget E :=
    ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hLinj)
      (LinearMap.range_eq_top.mpr hLsurj)
  exact ⟨e, rfl⟩

/-- The actual amplitude-divided shooting derivative is definitionally the
universal block map after the calculus reduction. -/
theorem amplitudeDividedEquation_hopfShooting_derivative_eq_block
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) :
    fderiv ℝ
        (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂))
        (0, (((0, h₀), 0) : HopfShootingUnknown E)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (HopfShootingUnknown E) =
    hopfShootingBlockLinearMap
      (fullStepReturnLinearization G hG hzero h₀)
      (fullStepReturnParameterLinearization G hG hzero h₀ v) ℓ₁ ℓ₂ := by
  rw [amplitudeDividedEquation_hopfShooting_unknown_fderiv]
  apply ContinuousLinearMap.ext
  intro du
  exact fderiv_hopfShootingZeroAmplitudeEquation_base_apply
    G hG hzero h₀ v ℓ₁ ℓ₂ du

/-- Final abstract shooting criterion: the two precise spectral conditions
imply the invertibility hypothesis consumed by amplitude division. -/
theorem amplitudeDividedEquation_hopfShooting_isInvertible
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (h₀ : ℝ)
    (v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (hK : HopfParameterColumnsTransverse
      (fullStepReturnLinearization G hG hzero h₀)
      (fullStepReturnParameterLinearization G hG hzero h₀ v))
    (hℓ : HopfGaugesSeparateFixedSpace
      (fullStepReturnLinearization G hG hzero h₀) ℓ₁ ℓ₂) :
    (fderiv ℝ
        (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero h₀ v ℓ₁ ℓ₂))
        (0, (((0, h₀), 0) : HopfShootingUnknown E)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (HopfShootingUnknown E)).IsInvertible := by
  rw [amplitudeDividedEquation_hopfShooting_derivative_eq_block]
  exact hopfShootingBlockLinearMap_isInvertible _ _ _ _ hK hℓ

end

end ProofProject
