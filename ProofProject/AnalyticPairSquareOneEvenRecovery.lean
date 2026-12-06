module

public import ProofProject.AnalyticPairSquareSeparateEvenRecovery

@[expose] public section


/-!
# Removing one mixed term by a signed reflection

If a pair-square germ is even in one signed coordinate and its
other generator is even under the same reflection, the mixed coefficient
may be absorbed into the square of the signed coordinate. We record both
coordinate orders used in the quadratic-GCD argument.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Remove the mixed term when the last scalar coordinate is the signed
amplitude. -/
theorem
    AnalyticPairSquareMembershipAt.exists_decomposition_without_cross_of_even_last
    {f z : ((P × ℝ) × ℝ) → ℝ}
    (hmem : AnalyticPairSquareMembershipAt f z (fun x ↦ x.2) 0)
    (hfEven : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hzEven : (fun x ↦ z (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] z) :
    ∃ quad residual : ((P × ℝ) × ℝ) → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ residual 0 ∧
      ∀ᶠ x in nhds 0,
        f x = z x ^ 2 * quad x + x.2 ^ 2 * residual x := by
  obtain ⟨quad0, cross0, residual0,
      hquad0, hcross0, hresidual0, hdecomp0⟩ := hmem.toAnalyticData
  let r := analyticPairSquareReflectSecond (P := P)
  have hrA : AnalyticAt ℝ r 0 := analyticAt_analyticPairSquareReflectSecond
  have hr0 : r 0 = 0 := analyticPairSquareReflectSecond_zero
  have hrT : Tendsto r (nhds 0) (nhds 0) := by
    simpa only [hr0] using hrA.continuousAt.tendsto
  let quad : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (quad0 x + quad0 (r x)) / 2
  let cross : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (cross0 x - cross0 (r x)) / 2
  let residual0Even : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (residual0 x + residual0 (r x)) / 2
  have hquad0r : AnalyticAt ℝ (fun x ↦ quad0 (r x)) 0 := by
    have hout : AnalyticAt ℝ quad0 (r 0) := by rw [hr0]; exact hquad0
    exact hout.comp hrA
  have hcross0r : AnalyticAt ℝ (fun x ↦ cross0 (r x)) 0 := by
    have hout : AnalyticAt ℝ cross0 (r 0) := by rw [hr0]; exact hcross0
    exact hout.comp hrA
  have hresidual0r : AnalyticAt ℝ (fun x ↦ residual0 (r x)) 0 := by
    have hout : AnalyticAt ℝ residual0 (r 0) := by
      rw [hr0]
      exact hresidual0
    exact hout.comp hrA
  have hquad : AnalyticAt ℝ quad 0 :=
    (hquad0.add hquad0r).div_const
  have hcross : AnalyticAt ℝ cross 0 :=
    (hcross0.sub hcross0r).div_const
  have hresidual0Even : AnalyticAt ℝ residual0Even 0 :=
    (hresidual0.add hresidual0r).div_const
  have hdecomp0r := hrT.eventually hdecomp0
  have hdecomp : ∀ᶠ x in nhds 0,
      f x = z x ^ 2 * quad x + z x * x.2 * cross x +
        x.2 ^ 2 * residual0Even x := by
    filter_upwards [hdecomp0, hdecomp0r, hfEven, hzEven] with
        x hx hxr hfx hzx
    change f (r x) = _ at hxr
    change f (r x) = f x at hfx
    change z (r x) = z x at hzx
    calc
      f x = (f x + f (r x)) / 2 := by rw [hfx]; ring
      _ = ((z x ^ 2 * quad0 x + z x * x.2 * cross0 x +
              x.2 ^ 2 * residual0 x) +
            (z (r x) ^ 2 * quad0 (r x) +
              z (r x) * (r x).2 * cross0 (r x) +
              (r x).2 ^ 2 * residual0 (r x))) / 2 := by
            rw [hx, hxr]
      _ = z x ^ 2 * quad x + z x * x.2 * cross x +
            x.2 ^ 2 * residual0Even x := by
            rw [hzx]
            dsimp only [r, analyticPairSquareReflectSecond,
              quad, cross, residual0Even]
            ring
  have hcrossFace : ∀ᶠ p : P × ℝ in nhds 0,
      cross (p, 0) = 0 := by
    filter_upwards [] with p
    dsimp only [cross, r, analyticPairSquareReflectSecond]
    ring
  obtain ⟨crossQuot, hcrossQuot, hcrossFactor⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hcross hcrossFace
  let residual : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    z x * crossQuot x + residual0Even x
  have hz : AnalyticAt ℝ z 0 := hmem.2.1
  have hresidual : AnalyticAt ℝ residual 0 :=
    (hz.mul hcrossQuot).add hresidual0Even
  refine ⟨quad, residual, hquad, hresidual, ?_⟩
  filter_upwards [hdecomp, hcrossFactor] with x hx hfactor
  rw [hx, hfactor]
  dsimp only [residual]
  ring

/-- Remove the mixed term when the middle scalar coordinate is the signed
amplitude. -/
theorem
    AnalyticPairSquareMembershipAt.exists_decomposition_without_cross_of_even_first
    {f z : ((P × ℝ) × ℝ) → ℝ}
    (hmem : AnalyticPairSquareMembershipAt f z (fun x ↦ x.1.2) 0)
    (hfEven : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hzEven : (fun x ↦ z (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] z) :
    ∃ quad residual : ((P × ℝ) × ℝ) → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ residual 0 ∧
      ∀ᶠ x in nhds 0,
        f x = z x ^ 2 * quad x + x.1.2 ^ 2 * residual x := by
  obtain ⟨quad0, cross0, residual0,
      hquad0, hcross0, hresidual0, hdecomp0⟩ := hmem.toAnalyticData
  let r := analyticPairSquareReflectFirst (P := P)
  have hrA : AnalyticAt ℝ r 0 := analyticAt_analyticPairSquareReflectFirst
  have hr0 : r 0 = 0 := analyticPairSquareReflectFirst_zero
  have hrT : Tendsto r (nhds 0) (nhds 0) := by
    simpa only [hr0] using hrA.continuousAt.tendsto
  let quad : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (quad0 x + quad0 (r x)) / 2
  let cross : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (cross0 x - cross0 (r x)) / 2
  let residual0Even : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (residual0 x + residual0 (r x)) / 2
  have hquad0r : AnalyticAt ℝ (fun x ↦ quad0 (r x)) 0 := by
    have hout : AnalyticAt ℝ quad0 (r 0) := by rw [hr0]; exact hquad0
    exact hout.comp hrA
  have hcross0r : AnalyticAt ℝ (fun x ↦ cross0 (r x)) 0 := by
    have hout : AnalyticAt ℝ cross0 (r 0) := by rw [hr0]; exact hcross0
    exact hout.comp hrA
  have hresidual0r : AnalyticAt ℝ (fun x ↦ residual0 (r x)) 0 := by
    have hout : AnalyticAt ℝ residual0 (r 0) := by
      rw [hr0]
      exact hresidual0
    exact hout.comp hrA
  have hquad : AnalyticAt ℝ quad 0 :=
    (hquad0.add hquad0r).div_const
  have hcross : AnalyticAt ℝ cross 0 :=
    (hcross0.sub hcross0r).div_const
  have hresidual0Even : AnalyticAt ℝ residual0Even 0 :=
    (hresidual0.add hresidual0r).div_const
  have hdecomp0r := hrT.eventually hdecomp0
  have hdecomp : ∀ᶠ x in nhds 0,
      f x = z x ^ 2 * quad x + z x * x.1.2 * cross x +
        x.1.2 ^ 2 * residual0Even x := by
    filter_upwards [hdecomp0, hdecomp0r, hfEven, hzEven] with
        x hx hxr hfx hzx
    change f (r x) = _ at hxr
    change f (r x) = f x at hfx
    change z (r x) = z x at hzx
    calc
      f x = (f x + f (r x)) / 2 := by rw [hfx]; ring
      _ = ((z x ^ 2 * quad0 x + z x * x.1.2 * cross0 x +
              x.1.2 ^ 2 * residual0 x) +
            (z (r x) ^ 2 * quad0 (r x) +
              z (r x) * (r x).1.2 * cross0 (r x) +
              (r x).1.2 ^ 2 * residual0 (r x))) / 2 := by
            rw [hx, hxr]
      _ = z x ^ 2 * quad x + z x * x.1.2 * cross x +
            x.1.2 ^ 2 * residual0Even x := by
            rw [hzx]
            dsimp only [r, analyticPairSquareReflectFirst,
              quad, cross, residual0Even]
            ring
  let swap := analyticCrossingSwap (P := P)
  have hswapA : AnalyticAt ℝ swap 0 := analyticAt_analyticCrossingSwap
  have hswap0 : swap 0 = 0 := analyticCrossingSwap_zero
  let crossSwap : ((P × ℝ) × ℝ) → ℝ := cross ∘ swap
  have hcrossSwap : AnalyticAt ℝ crossSwap 0 := by
    have hout : AnalyticAt ℝ cross (swap 0) := by rw [hswap0]; exact hcross
    exact hout.comp hswapA
  have hcrossSwapFace : ∀ᶠ p : P × ℝ in nhds 0,
      crossSwap (p, 0) = 0 := by
    filter_upwards [] with p
    rcases p with ⟨p, b⟩
    change cross (analyticCrossingSwap ((p, b), 0)) = 0
    rw [analyticCrossingSwap_apply]
    dsimp only [cross, r, analyticPairSquareReflectFirst]
    ring
  obtain ⟨crossSwapQuot, hcrossSwapQuot, hcrossSwapFactor⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hcrossSwap hcrossSwapFace
  let crossQuot : ((P × ℝ) × ℝ) → ℝ := crossSwapQuot ∘ swap
  have hcrossQuot : AnalyticAt ℝ crossQuot 0 := by
    have hout : AnalyticAt ℝ crossSwapQuot (swap 0) := by
      rw [hswap0]
      exact hcrossSwapQuot
    exact hout.comp hswapA
  have hswapT : Tendsto swap (nhds 0) (nhds 0) := by
    simpa only [hswap0] using hswapA.continuousAt.tendsto
  have hswapSelf (x : (P × ℝ) × ℝ) : swap (swap x) = x := by
    exact analyticCrossingSwap_self x
  have hcrossFactorPull := hswapT.eventually hcrossSwapFactor
  have hcrossFactor : ∀ᶠ x in nhds 0,
      cross x = x.1.2 * crossQuot x := by
    filter_upwards [hcrossFactorPull] with x hx
    change crossSwap (swap x) = (swap x).2 * crossSwapQuot (swap x) at hx
    change cross (swap (swap x)) = (swap x).2 * crossSwapQuot (swap x) at hx
    rw [hswapSelf] at hx
    change cross x = x.1.2 * crossSwapQuot (swap x) at hx
    exact hx
  let residual : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    z x * crossQuot x + residual0Even x
  have hz : AnalyticAt ℝ z 0 := hmem.2.1
  have hresidual : AnalyticAt ℝ residual 0 :=
    (hz.mul hcrossQuot).add hresidual0Even
  refine ⟨quad, residual, hquad, hresidual, ?_⟩
  filter_upwards [hdecomp, hcrossFactor] with x hx hfactor
  rw [hx, hfactor]
  dsimp only [residual]
  ring

end

end ProofProject
