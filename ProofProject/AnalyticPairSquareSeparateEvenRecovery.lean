module

public import ProofProject.AnalyticCrossingHadamardDivision
public import ProofProject.AnalyticCoefficientIncrement
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnConstructor

@[expose] public section


/-!
# Separately even pair squares and endpoint recovery

The remainder belongs to `(p*a, y*q)^2`. Separate invariance
under the two signed-amplitude reflections has an additional consequence:
the coefficient of the mixed generator can be chosen divisible by `p*y`.
After the recovery identity `p^2 = u*d`, the three square generators are
therefore exactly

* `d * a^2`,
* `d * y^2 * a * q`, and
* `y^2 * q^2`.

This module proves that analytic reduction abstractly. It also keeps the
coefficient of `y^2*q^2` fixed while restricting it to a convergent chart,
so the later adapted quotient `-f₂/ell` is formed from the coefficient that
actually occurs in the square decomposition.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Reflection of the first signed amplitude in `(P × ℝ) × ℝ`. -/
def analyticPairSquareReflectFirst (x : (P × ℝ) × ℝ) :
    (P × ℝ) × ℝ :=
  ((x.1.1, -x.1.2), x.2)

/-- Reflection of the second signed amplitude in `(P × ℝ) × ℝ`. -/
def analyticPairSquareReflectSecond (x : (P × ℝ) × ℝ) :
    (P × ℝ) × ℝ :=
  (x.1, -x.2)

@[simp]
theorem analyticPairSquareReflectFirst_zero :
    analyticPairSquareReflectFirst (P := P) 0 = 0 := by
  ext <;> simp [analyticPairSquareReflectFirst]

@[simp]
theorem analyticPairSquareReflectSecond_zero :
    analyticPairSquareReflectSecond (P := P) 0 = 0 := by
  ext <;> simp [analyticPairSquareReflectSecond]

theorem analyticAt_analyticPairSquareReflectFirst :
    AnalyticAt ℝ (analyticPairSquareReflectFirst (P := P)) 0 := by
  change AnalyticAt ℝ (fun x : (P × ℝ) × ℝ ↦
    ((x.1.1, -x.1.2), x.2)) 0
  exact ((analyticAt_fst.comp analyticAt_fst).prod
    (analyticAt_snd.comp analyticAt_fst).neg).prod analyticAt_snd

theorem analyticAt_analyticPairSquareReflectSecond :
    AnalyticAt ℝ (analyticPairSquareReflectSecond (P := P)) 0 := by
  change AnalyticAt ℝ (fun x : (P × ℝ) × ℝ ↦
    (x.1, -x.2)) 0
  exact analyticAt_fst.prod analyticAt_snd.neg

/-- A pair-square decomposition whose target and generators have the
expected independent signed parities can be chosen so that its mixed
coefficient is itself divisible by the product of the two amplitudes.

No uniqueness of the original square decomposition is used: averaging over
the two commuting reflections first selects the required parity component,
and analytic crossing division then supplies the quotient. -/
theorem
    AnalyticPairSquareMembershipAt.exists_decomposition_with_cross_amplitude_factor
    {f z s : ((P × ℝ) × ℝ) → ℝ}
    (hmem : AnalyticPairSquareMembershipAt f z s 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hzFirst : (fun x ↦ z (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] fun x ↦ -z x)
    (hzSecond : (fun x ↦ z (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] z)
    (hsFirst : (fun x ↦ s (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] s)
    (hsSecond : (fun x ↦ s (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] fun x ↦ -s x) :
    ∃ quad mixed opposite : ((P × ℝ) × ℝ) → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ mixed 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds 0,
        f x = z x ^ 2 * quad x +
          z x * s x * (x.1.2 * x.2 * mixed x) +
          s x ^ 2 * opposite x := by
  obtain ⟨quad0, cross0, opposite0,
      hquad0, hcross0, hopposite0, hdecomp0⟩ :=
    hmem.toAnalyticData
  let r₁ := analyticPairSquareReflectFirst (P := P)
  let r₂ := analyticPairSquareReflectSecond (P := P)
  have hr₁A : AnalyticAt ℝ r₁ 0 := by
    exact analyticAt_analyticPairSquareReflectFirst
  have hr₂A : AnalyticAt ℝ r₂ 0 := by
    exact analyticAt_analyticPairSquareReflectSecond
  have hr₁0 : r₁ 0 = 0 := by
    simpa only [r₁] using
      (analyticPairSquareReflectFirst_zero (P := P))
  have hr₂0 : r₂ 0 = 0 := by
    simpa only [r₂] using
      (analyticPairSquareReflectSecond_zero (P := P))
  have hr₁T : Tendsto r₁ (nhds 0) (nhds 0) := by
    simpa only [hr₁0] using hr₁A.continuousAt.tendsto
  have hr₂T : Tendsto r₂ (nhds 0) (nhds 0) := by
    simpa only [hr₂0] using hr₂A.continuousAt.tendsto
  let quad1 : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (quad0 x + quad0 (r₁ x)) / 2
  let cross1 : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (cross0 x - cross0 (r₁ x)) / 2
  let opposite1 : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (opposite0 x + opposite0 (r₁ x)) / 2
  have hquad0r₁ : AnalyticAt ℝ (fun x ↦ quad0 (r₁ x)) 0 := by
    have h : AnalyticAt ℝ quad0 (r₁ 0) := by simpa only [hr₁0] using hquad0
    exact h.comp hr₁A
  have hcross0r₁ : AnalyticAt ℝ (fun x ↦ cross0 (r₁ x)) 0 := by
    have h : AnalyticAt ℝ cross0 (r₁ 0) := by simpa only [hr₁0] using hcross0
    exact h.comp hr₁A
  have hopposite0r₁ :
      AnalyticAt ℝ (fun x ↦ opposite0 (r₁ x)) 0 := by
    have h : AnalyticAt ℝ opposite0 (r₁ 0) := by
      simpa only [hr₁0] using hopposite0
    exact h.comp hr₁A
  have hquad1 : AnalyticAt ℝ quad1 0 :=
    (hquad0.add hquad0r₁).div_const
  have hcross1 : AnalyticAt ℝ cross1 0 :=
    (hcross0.sub hcross0r₁).div_const
  have hopposite1 : AnalyticAt ℝ opposite1 0 :=
    (hopposite0.add hopposite0r₁).div_const
  have hdecomp0r₁ := hr₁T.eventually hdecomp0
  have hdecomp1 : ∀ᶠ x in nhds 0,
      f x = z x ^ 2 * quad1 x + z x * s x * cross1 x +
        s x ^ 2 * opposite1 x := by
    filter_upwards [hdecomp0, hdecomp0r₁, hfFirst, hzFirst, hsFirst] with
        x hx hxr hfx hzx hsx
    change f (r₁ x) = _ at hxr
    change f (r₁ x) = f x at hfx
    change z (r₁ x) = -z x at hzx
    change s (r₁ x) = s x at hsx
    calc
      f x = (f x + f (r₁ x)) / 2 := by rw [hfx]; ring
      _ = ((z x ^ 2 * quad0 x + z x * s x * cross0 x +
              s x ^ 2 * opposite0 x) +
            (z (r₁ x) ^ 2 * quad0 (r₁ x) +
              z (r₁ x) * s (r₁ x) * cross0 (r₁ x) +
              s (r₁ x) ^ 2 * opposite0 (r₁ x))) / 2 := by
            rw [hx, hxr]
      _ = z x ^ 2 * quad1 x + z x * s x * cross1 x +
            s x ^ 2 * opposite1 x := by
            rw [hzx, hsx]
            dsimp only [quad1, cross1, opposite1]
            ring
  let quad : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (quad1 x + quad1 (r₂ x)) / 2
  let cross : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (cross1 x - cross1 (r₂ x)) / 2
  let opposite : ((P × ℝ) × ℝ) → ℝ := fun x ↦
    (opposite1 x + opposite1 (r₂ x)) / 2
  have hquad1r₂ : AnalyticAt ℝ (fun x ↦ quad1 (r₂ x)) 0 := by
    have h : AnalyticAt ℝ quad1 (r₂ 0) := by simpa only [hr₂0] using hquad1
    exact h.comp hr₂A
  have hcross1r₂ : AnalyticAt ℝ (fun x ↦ cross1 (r₂ x)) 0 := by
    have h : AnalyticAt ℝ cross1 (r₂ 0) := by
      simpa only [hr₂0] using hcross1
    exact h.comp hr₂A
  have hopposite1r₂ :
      AnalyticAt ℝ (fun x ↦ opposite1 (r₂ x)) 0 := by
    have h : AnalyticAt ℝ opposite1 (r₂ 0) := by
      simpa only [hr₂0] using hopposite1
    exact h.comp hr₂A
  have hquad : AnalyticAt ℝ quad 0 :=
    (hquad1.add hquad1r₂).div_const
  have hcross : AnalyticAt ℝ cross 0 :=
    (hcross1.sub hcross1r₂).div_const
  have hopposite : AnalyticAt ℝ opposite 0 :=
    (hopposite1.add hopposite1r₂).div_const
  have hdecomp1r₂ := hr₂T.eventually hdecomp1
  have hfSecond' : (fun x ↦ f (r₂ x)) =ᶠ[nhds 0] f := by
    simpa only [r₂] using hfSecond
  have hzSecond' : (fun x ↦ z (r₂ x)) =ᶠ[nhds 0] z := by
    simpa only [r₂] using hzSecond
  have hsSecond' : (fun x ↦ s (r₂ x)) =ᶠ[nhds 0] fun x ↦ -s x := by
    simpa only [r₂] using hsSecond
  have hdecomp : ∀ᶠ x in nhds 0,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * opposite x := by
    filter_upwards [hdecomp1, hdecomp1r₂, hfSecond', hzSecond',
        hsSecond'] with x hx hxr hfx hzx hsx
    change f (r₂ x) = _ at hxr
    change f (r₂ x) = f x at hfx
    change z (r₂ x) = z x at hzx
    change s (r₂ x) = -s x at hsx
    calc
      f x = (f x + f (r₂ x)) / 2 := by rw [hfx]; ring
      _ = ((z x ^ 2 * quad1 x + z x * s x * cross1 x +
              s x ^ 2 * opposite1 x) +
            (z (r₂ x) ^ 2 * quad1 (r₂ x) +
              z (r₂ x) * s (r₂ x) * cross1 (r₂ x) +
              s (r₂ x) ^ 2 * opposite1 (r₂ x))) / 2 := by
            rw [hx, hxr]
      _ = z x ^ 2 * quad x + z x * s x * cross x +
            s x ^ 2 * opposite x := by
            rw [hzx, hsx]
            dsimp only [quad, cross, opposite]
            ring
  have haxisLast : ∀ᶠ pc : P × ℝ in nhds 0,
      cross (pc, 0) = 0 := by
    filter_upwards [] with pc
    dsimp only [cross, r₂, analyticPairSquareReflectSecond]
    ring
  have haxisMiddle : ∀ᶠ pd : P × ℝ in nhds 0,
      cross ((pd.1, 0), pd.2) = 0 := by
    filter_upwards [] with pd
    dsimp only [cross, cross1, r₁, r₂,
      analyticPairSquareReflectFirst, analyticPairSquareReflectSecond]
    ring
  obtain ⟨mixed, hmixed, hcrossFactor⟩ :=
    exists_analyticAt_crossing_factor_of_axis_values (f := cross)
      hcross haxisLast haxisMiddle
  refine ⟨quad, mixed, opposite, hquad, hmixed, hopposite, ?_⟩
  filter_upwards [hdecomp, hcrossFactor] with x hx hfactor
  rw [hx, hfactor]

/-- The preceding parity-normalized pair square, together with
`z = p*a`, `s = y*q`, and the endpoint recovery `p² = u*d`, has exactly
the three-term intrinsic form. The last coefficient is the
selected coefficient of `y²*q²`. -/
theorem
    AnalyticPairSquareMembershipAt.exists_recovered_separately_even_decomposition
    {f z s a q u d : ((P × ℝ) × ℝ) → ℝ}
    (hmem : AnalyticPairSquareMembershipAt f z s 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hzFirst : (fun x ↦ z (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] fun x ↦ -z x)
    (hzSecond : (fun x ↦ z (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] z)
    (hsFirst : (fun x ↦ s (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] s)
    (hsSecond : (fun x ↦ s (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] fun x ↦ -s x)
    (hu : AnalyticAt ℝ u 0)
    (hzGenerator : ∀ᶠ x in nhds 0, z x = x.1.2 * a x)
    (hsGenerator : ∀ᶠ x in nhds 0, s x = x.2 * q x)
    (hrecovery : ∀ᶠ x in nhds 0, x.1.2 ^ 2 = u x * d x) :
    ∃ coeffA coeffMixed f₂ : ((P × ℝ) × ℝ) → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ AnalyticAt ℝ coeffMixed 0 ∧
      AnalyticAt ℝ f₂ 0 ∧
      ∀ᶠ x in nhds 0,
        f x = d x * a x ^ 2 * coeffA x +
          d x * x.2 ^ 2 * a x * q x * coeffMixed x +
          x.2 ^ 2 * q x ^ 2 * f₂ x := by
  obtain ⟨quad, mixed, opposite, hquad, hmixed, hopposite, hdecomp⟩ :=
    hmem.exists_decomposition_with_cross_amplitude_factor
      hfFirst hfSecond hzFirst hzSecond hsFirst hsSecond
  let coeffA : ((P × ℝ) × ℝ) → ℝ := fun x ↦ u x * quad x
  let coeffMixed : ((P × ℝ) × ℝ) → ℝ := fun x ↦ u x * mixed x
  have hcoeffA : AnalyticAt ℝ coeffA 0 := hu.mul hquad
  have hcoeffMixed : AnalyticAt ℝ coeffMixed 0 := hu.mul hmixed
  refine ⟨coeffA, coeffMixed, opposite, hcoeffA, hcoeffMixed,
    hopposite, ?_⟩
  filter_upwards [hdecomp, hzGenerator, hsGenerator, hrecovery] with
      x hx hzX hsX hrec
  calc
    f x = z x ^ 2 * quad x +
        z x * s x * (x.1.2 * x.2 * mixed x) +
        s x ^ 2 * opposite x := hx
    _ = x.1.2 ^ 2 * a x ^ 2 * quad x +
        x.1.2 ^ 2 * x.2 ^ 2 * a x * q x * mixed x +
        x.2 ^ 2 * q x ^ 2 * opposite x := by
      rw [hzX, hsX]
      ring
    _ = d x * a x ^ 2 * coeffA x +
        d x * x.2 ^ 2 * a x * q x * coeffMixed x +
        x.2 ^ 2 * q x ^ 2 * opposite x := by
      rw [hrec]
      dsimp only [coeffA, coeffMixed]
      ring

/-- Sampling the recovered separately-even decomposition keeps its actual
`y²*q²` coefficient fixed, proves that coefficient eventually bounded, and
gives the adapted quotient-scale increment of the adapted quotient `-f₂/ell`. -/
theorem
    AnalyticPairSquareMembershipAt.exists_sampled_recovered_separately_even_coefficient
    {f z s a q u d ell : ((P × ℝ) × ℝ) → ℝ}
    (hmem : AnalyticPairSquareMembershipAt f z s 0)
    (hfFirst : (fun x ↦ f (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] f)
    (hfSecond : (fun x ↦ f (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] f)
    (hzFirst : (fun x ↦ z (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] fun x ↦ -z x)
    (hzSecond : (fun x ↦ z (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] z)
    (hsFirst : (fun x ↦ s (analyticPairSquareReflectFirst x))
      =ᶠ[nhds 0] s)
    (hsSecond : (fun x ↦ s (analyticPairSquareReflectSecond x))
      =ᶠ[nhds 0] fun x ↦ -s x)
    (hu : AnalyticAt ℝ u 0)
    (hzGenerator : ∀ᶠ x in nhds 0, z x = x.1.2 * a x)
    (hsGenerator : ∀ᶠ x in nhds 0, s x = x.2 * q x)
    (hrecovery : ∀ᶠ x in nhds 0, x.1.2 ^ 2 = u x * d x)
    (hell : AnalyticAt ℝ ell 0) (hell0 : ell 0 ≠ 0)
    {sample : ℕ → ((P × ℝ) × ℝ)}
    (hsample : Tendsto sample atTop (nhds 0))
    {S : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hS : ∀ n, 0 ≤ S n)
    (hstep : ∀ᶠ n in atTop,
      ‖sample (n + 1) - sample n‖ ≤ C * S n) :
    ∃ coeffA coeffMixed f₂ : ((P × ℝ) × ℝ) → ℝ,
      AnalyticAt ℝ coeffA 0 ∧ AnalyticAt ℝ coeffMixed 0 ∧
      AnalyticAt ℝ f₂ 0 ∧
      (∀ᶠ x in nhds 0,
        f x = d x * a x ^ 2 * coeffA x +
          d x * x.2 ^ 2 * a x * q x * coeffMixed x +
          x.2 ^ 2 * q x ^ 2 * f₂ x) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ (sample n)| ≤ B) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
        |-f₂ (sample (n + 1)) / ell (sample (n + 1)) -
            (-f₂ (sample n) / ell (sample n))| ≤ D * S n := by
  obtain ⟨coeffA, coeffMixed, f₂,
      hcoeffA, hcoeffMixed, hf₂, hdecomp⟩ :=
    hmem.exists_recovered_separately_even_decomposition
      hfFirst hfSecond hzFirst hzSecond hsFirst hsSecond hu
        hzGenerator hsGenerator hrecovery
  have hf₂T : Tendsto (fun n ↦ f₂ (sample n)) atTop (nhds (f₂ 0)) :=
    hf₂.continuousAt.tendsto.comp hsample
  have habsT : Tendsto (fun n ↦ |f₂ (sample n)|) atTop
      (nhds |f₂ 0|) := by
    simpa only [Function.comp_def] using
      (continuous_abs.tendsto (f₂ 0)).comp hf₂T
  let B : ℝ := |f₂ 0| + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hf₂Bound : ∀ᶠ n in atTop, |f₂ (sample n)| ≤ B := by
    have hlt : ∀ᶠ n in atTop, |f₂ (sample n)| < |f₂ 0| + 1 :=
      (tendsto_order.1 habsT).2 _ (by linarith)
    exact hlt.mono fun _ hn ↦ hn.le
  let kappa : ((P × ℝ) × ℝ) → ℝ := fun x ↦ -f₂ x / ell x
  have hkappa : AnalyticAt ℝ kappa 0 := by
    change AnalyticAt ℝ ((fun x ↦ -f₂ x) / ell) 0
    exact hf₂.neg.div hell hell0
  obtain ⟨D, hD, hkappaIncrement⟩ :=
    AnalyticAt.exists_eventually_abs_comp_succ_sub_le
      hkappa hsample hC hS hstep
  exact ⟨coeffA, coeffMixed, f₂, hcoeffA, hcoeffMixed, hf₂,
    hdecomp, ⟨B, hB, hf₂Bound⟩, D, hD, by
      simpa only [kappa] using hkappaIncrement⟩

end

end ProofProject
