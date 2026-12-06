module

public import ProofProject.AnalyticCoordinateHadamard
public import ProofProject.AnalyticFourLineColonCancellation
public import ProofProject.SixNodeTwoFaceCubicGcdHorizontalFaceMembershipBoundary

@[expose] public section


/-!
# Reduction of the cubic-gcd horizontal face to one explicit quadratic law

After the horizontal coordinate is removed by analytic Hadamard
division, the remaining problem lives on `(((p,c),d),b)` and has generator

`(b-c-d)*b + t*c*d`.

This file performs that reduction completely. It also gives an explicit
linear involution of the four-line arrangement which exchanges the two
quadratic monomials, so only the displayed normalization (rather than a
second reflected normalization) remains as an input.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Restriction of `(b-c-d)*b` to the horizontal face. -/
def analyticFourLineHorizontalFacePrimaryGenerator
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) : ℝ :=
  (x.2 - x.1.1.2 - x.1.2) * x.2

/-- Restriction of `c*d` to the horizontal face. -/
def analyticFourLineHorizontalFaceOppositeGenerator
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) : ℝ :=
  x.1.1.2 * x.1.2

theorem analyticAt_analyticFourLineHorizontalFacePrimaryGenerator :
    AnalyticAt ℝ
      (analyticFourLineHorizontalFacePrimaryGenerator (P := P)) 0 := by
  unfold analyticFourLineHorizontalFacePrimaryGenerator
  have hb : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦ x.2) 0 :=
    analyticAt_snd
  have hc : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦ x.1.1.2) 0 :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hd : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦ x.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  exact ((hb.sub hc).sub hd).mul hb

theorem analyticAt_analyticFourLineHorizontalFaceOppositeGenerator :
    AnalyticAt ℝ
      (analyticFourLineHorizontalFaceOppositeGenerator (P := P)) 0 := by
  unfold analyticFourLineHorizontalFaceOppositeGenerator
  have hc : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦ x.1.1.2) 0 :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hd : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦ x.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  exact hc.mul hd

@[simp]
theorem analyticFourLineHorizontalLinearEquiv_symm_faceZero
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    (analyticFourLineHorizontalLinearEquiv (P := P)).symm (x, 0) =
      ((((x.1.1.1, 0), x.1.1.2), x.1.2), x.2) := rfl

@[simp]
theorem analyticFourLineHorizontalCoordinate_symm_faceZero
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLineHorizontalCoordinate
        ((analyticFourLineHorizontalLinearEquiv (P := P)).symm (x, 0)) =
      0 := rfl

@[simp]
theorem analyticFourLinePrimaryGenerator_symm_faceZero
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLinePrimaryGenerator
        ((analyticFourLineHorizontalLinearEquiv (P := P)).symm (x, 0)) =
      analyticFourLineHorizontalFacePrimaryGenerator x := rfl

@[simp]
theorem analyticFourLineOppositeGenerator_symm_faceZero
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLineOppositeGenerator
        ((analyticFourLineHorizontalLinearEquiv (P := P)).symm (x, 0)) =
      analyticFourLineHorizontalFaceOppositeGenerator x := rfl

/-- The four-line symmetry

`(a,b,c,d) ↦ (c,-d,a,-b)`

on the hyperplane `a-b+c+d=0`.  In `(c,d,b)` coordinates this is
`(c,d,b) ↦ (b-c-d,-b,-d)`.  It is an involution and exchanges `ab` and
`cd`, with a common minus sign. -/
noncomputable def analyticFourLineHorizontalFacePairSwapLinearEquiv :
    AnalyticFourLineHorizontalFaceSource (P := P) ≃L[ℝ]
      AnalyticFourLineHorizontalFaceSource (P := P) :=
  ({
    toFun := fun x ↦
      (((x.1.1.1, x.2 - x.1.1.2 - x.1.2), -x.2), -x.1.2)
    invFun := fun x ↦
      (((x.1.1.1, x.2 - x.1.1.2 - x.1.2), -x.2), -x.1.2)
    left_inv := by intro x; ext <;> simp <;> ring
    right_inv := by intro x; ext <;> simp <;> ring
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro t x; ext <;> simp [smul_sub] <;> ring
  } : AnalyticFourLineHorizontalFaceSource (P := P) ≃ₗ[ℝ]
      AnalyticFourLineHorizontalFaceSource (P := P)).toContinuousLinearEquiv

@[simp]
theorem analyticFourLineHorizontalFacePairSwapLinearEquiv_apply
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLineHorizontalFacePairSwapLinearEquiv (P := P) x =
      (((x.1.1.1, x.2 - x.1.1.2 - x.1.2), -x.2), -x.1.2) := rfl

@[simp]
theorem analyticFourLineHorizontalFacePairSwapLinearEquiv_symm_apply
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    (analyticFourLineHorizontalFacePairSwapLinearEquiv (P := P)).symm x =
      (((x.1.1.1, x.2 - x.1.1.2 - x.1.2), -x.2), -x.1.2) := rfl

theorem analyticFourLineHorizontalFacePrimaryGenerator_pairSwap
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLineHorizontalFacePrimaryGenerator
        (analyticFourLineHorizontalFacePairSwapLinearEquiv (P := P) x) =
      -analyticFourLineHorizontalFaceOppositeGenerator x := by
  change
    ((-x.1.2 - (x.2 - x.1.1.2 - x.1.2) - (-x.2)) * (-x.1.2)) =
      -(x.1.1.2 * x.1.2)
  ring

theorem analyticFourLineHorizontalFaceOppositeGenerator_pairSwap
    (x : AnalyticFourLineHorizontalFaceSource (P := P)) :
    analyticFourLineHorizontalFaceOppositeGenerator
        (analyticFourLineHorizontalFacePairSwapLinearEquiv (P := P) x) =
      -analyticFourLineHorizontalFacePrimaryGenerator x := by
  change (x.2 - x.1.1.2 - x.1.2) * (-x.2) =
    -((x.2 - x.1.1.2 - x.1.2) * x.2)
  ring

/-- The one singular analytic input after all elementary
reductions: a function vanishing on the real zero germ of
`(b-c-d)*b + t*c*d` is divisible by that germ.

The coefficient `t` may depend analytically on every face variable. -/
def AnalyticFourLineNormalizedPrimaryFaceDivisionLaw : Prop :=
  ∀ (f t : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ),
    AnalyticAt ℝ f 0 →
    AnalyticAt ℝ t 0 →
    (∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFacePrimaryGenerator x +
          t x * analyticFourLineHorizontalFaceOppositeGenerator x = 0 →
        f x = 0) →
    ∃ q : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0,
        f x =
          (analyticFourLineHorizontalFacePrimaryGenerator x +
            t x * analyticFourLineHorizontalFaceOppositeGenerator x) * q x

/-- The explicit four-line involution derives division by the opposite
normalization `c*d + t*(b-c-d)*b` from the single primary-normalized law. -/
theorem exists_analyticAt_divide_fourLineHorizontalFace_oppositeNormalized
    (hlaw : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw)
    (f t : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ)
    (hf : AnalyticAt ℝ f 0) (ht : AnalyticAt ℝ t 0)
    (hzero : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFaceOppositeGenerator x +
          t x * analyticFourLineHorizontalFacePrimaryGenerator x = 0 →
        f x = 0) :
    ∃ q : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0,
        f x =
          (analyticFourLineHorizontalFaceOppositeGenerator x +
            t x * analyticFourLineHorizontalFacePrimaryGenerator x) * q x := by
  let e := analyticFourLineHorizontalFacePairSwapLinearEquiv (P := ℝ)
  let f' := f ∘ e.symm
  let t' := t ∘ e.symm
  have he0 : e.symm 0 = 0 := e.symm.map_zero
  have hf' : AnalyticAt ℝ f' 0 := by
    have hout : AnalyticAt ℝ f (e.symm 0) := by simpa only [he0] using hf
    exact hout.comp (e.symm.analyticAt 0)
  have ht' : AnalyticAt ℝ t' 0 := by
    have hout : AnalyticAt ℝ t (e.symm 0) := by simpa only [he0] using ht
    exact hout.comp (e.symm.analyticAt 0)
  have heT : Tendsto e.symm (nhds 0) (nhds 0) := by
    have hc : Tendsto e.symm
        (nhds (0 : AnalyticFourLineHorizontalFaceSource (P := ℝ)))
        (nhds (e.symm 0)) := e.symm.continuousAt
    rw [e.symm.map_zero] at hc
    exact hc
  have hzero' : ∀ᶠ x in nhds 0,
      analyticFourLineHorizontalFacePrimaryGenerator x +
          t' x * analyticFourLineHorizontalFaceOppositeGenerator x = 0 →
        f' x = 0 := by
    have hpull := heT.eventually hzero
    filter_upwards [hpull] with x hx
    intro hnormal
    apply hx
    have hprimary :=
      analyticFourLineHorizontalFacePrimaryGenerator_pairSwap (e.symm x)
    have hopposite :=
      analyticFourLineHorizontalFaceOppositeGenerator_pairSwap (e.symm x)
    rw [e.apply_symm_apply] at hprimary hopposite
    dsimp only [t', Function.comp_apply] at hnormal
    rw [hprimary, hopposite] at hnormal
    linarith
  obtain ⟨q', hq', hdiv'⟩ := hlaw f' t' hf' ht' hzero'
  let q := fun x ↦ -q' (e x)
  have hq : AnalyticAt ℝ q 0 := by
    have heMap0 : e 0 = 0 := e.map_zero
    have hout : AnalyticAt ℝ q' (e 0) := by simpa only [heMap0] using hq'
    exact (hout.comp (e.analyticAt 0)).neg
  have heForwardT : Tendsto e (nhds 0) (nhds 0) := by
    have hc : Tendsto e
        (nhds (0 : AnalyticFourLineHorizontalFaceSource (P := ℝ)))
        (nhds (e 0)) := e.continuousAt
    rw [e.map_zero] at hc
    exact hc
  refine ⟨q, hq, ?_⟩
  have hpull := heForwardT.eventually hdiv'
  filter_upwards [hpull] with x hx
  dsimp only [f', t', q, Function.comp_apply] at hx ⊢
  rw [e.symm_apply_apply] at hx
  rw [analyticFourLineHorizontalFacePrimaryGenerator_pairSwap,
    analyticFourLineHorizontalFaceOppositeGenerator_pairSwap] at hx
  linarith

/-- Face-level division before unit normalization.  This is the narrow
principal-ideal statement needed after horizontal Hadamard division. -/
def AnalyticFourLineHorizontalFacePrincipalDivisionLaw : Prop :=
  ∀ (f z a b : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ),
    AnalyticAt ℝ f 0 →
    AnalyticAt ℝ z 0 →
    AnalyticAt ℝ a 0 →
    AnalyticAt ℝ b 0 →
    (∀ᶠ x in nhds 0,
      z x = a x * analyticFourLineHorizontalFacePrimaryGenerator x +
        b x * analyticFourLineHorizontalFaceOppositeGenerator x) →
    (a 0 ≠ 0 ∨ b 0 ≠ 0) →
    (∀ᶠ x in nhds 0, z x = 0 → f x = 0) →
    ∃ q : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ,
      AnalyticAt ℝ q 0 ∧ ∀ᶠ x in nhds 0, f x = z x * q x

/-- Dividing by the nonzero coefficient at the origin reduces an arbitrary
generator row to one of the two normalized forms.  The four-line involution
then reduces both cases to `AnalyticFourLineNormalizedPrimaryFaceDivisionLaw`. -/
theorem analyticFourLineHorizontalFacePrincipalDivisionLaw_of_normalizedPrimary
    (hlaw : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw) :
    AnalyticFourLineHorizontalFacePrincipalDivisionLaw := by
  intro f z a b hf _hz ha hb hz hrow hzero
  rcases hrow with ha0 | hb0
  · let ainv : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ := a⁻¹
    let t := b * ainv
    let normal := fun x ↦
      analyticFourLineHorizontalFacePrimaryGenerator x +
        t x * analyticFourLineHorizontalFaceOppositeGenerator x
    have hainv : AnalyticAt ℝ ainv 0 := by
      exact ha.inv ha0
    have ht : AnalyticAt ℝ t 0 := hb.mul hainv
    have haNe : ∀ᶠ x in nhds 0, a x ≠ 0 :=
      ha.continuousAt.tendsto.eventually (eventually_ne_nhds ha0)
    have hznormal : ∀ᶠ x in nhds 0, z x = a x * normal x := by
      filter_upwards [hz, haNe] with x hx hax
      rw [hx]
      dsimp only [normal, t, ainv, Pi.mul_apply, Pi.inv_apply]
      field_simp
      <;> ring
    have hnormalZero : ∀ᶠ x in nhds 0, normal x = 0 → f x = 0 := by
      filter_upwards [hznormal, hzero] with x hx hfx
      intro hn
      apply hfx
      rw [hx, hn, mul_zero]
    obtain ⟨q0, hq0, hdiv0⟩ := hlaw f t hf ht (by
      simpa only [normal] using hnormalZero)
    let q := ainv * q0
    have hq : AnalyticAt ℝ q 0 := hainv.mul hq0
    refine ⟨q, hq, ?_⟩
    filter_upwards [hdiv0, hznormal, haNe] with x hfx hzx hax
    change f x = normal x * q0 x at hfx
    dsimp only [q, ainv, Pi.mul_apply, Pi.inv_apply]
    rw [hfx, hzx]
    field_simp
  · let binv : AnalyticFourLineHorizontalFaceSource (P := ℝ) → ℝ := b⁻¹
    let t := a * binv
    let normal := fun x ↦
      analyticFourLineHorizontalFaceOppositeGenerator x +
        t x * analyticFourLineHorizontalFacePrimaryGenerator x
    have hbinv : AnalyticAt ℝ binv 0 := by
      exact hb.inv hb0
    have ht : AnalyticAt ℝ t 0 := ha.mul hbinv
    have hbNe : ∀ᶠ x in nhds 0, b x ≠ 0 :=
      hb.continuousAt.tendsto.eventually (eventually_ne_nhds hb0)
    have hznormal : ∀ᶠ x in nhds 0, z x = b x * normal x := by
      filter_upwards [hz, hbNe] with x hx hbx
      rw [hx]
      dsimp only [normal, t, binv, Pi.mul_apply, Pi.inv_apply]
      field_simp
      <;> ring
    have hnormalZero : ∀ᶠ x in nhds 0, normal x = 0 → f x = 0 := by
      filter_upwards [hznormal, hzero] with x hx hfx
      intro hn
      apply hfx
      rw [hx, hn, mul_zero]
    obtain ⟨q0, hq0, hdiv0⟩ :=
      exists_analyticAt_divide_fourLineHorizontalFace_oppositeNormalized
        hlaw f t hf ht (by simpa only [normal] using hnormalZero)
    let q := binv * q0
    have hq : AnalyticAt ℝ q 0 := hbinv.mul hq0
    refine ⟨q, hq, ?_⟩
    filter_upwards [hdiv0, hznormal, hbNe] with x hfx hzx hbx
    change f x = normal x * q0 x at hfx
    dsimp only [q, binv, Pi.mul_apply, Pi.inv_apply]
    rw [hfx, hzx]
    field_simp

/-- Horizontal analytic Hadamard division lifts the face principal-division
law to the exact pair-ideal law used by the cubic-gcd endpoint proof. -/
theorem analyticFourLineHorizontalReducedFaceDivisionLaw_of_facePrincipal
    (hlaw : AnalyticFourLineHorizontalFacePrincipalDivisionLaw) :
    AnalyticFourLineHorizontalReducedFaceDivisionLaw := by
  intro f z a b hf hz ha hb hzEq hrow hzero
  let e := analyticFourLineHorizontalLinearEquiv (P := ℝ)
  let embed : AnalyticFourLineHorizontalFaceSource (P := ℝ) →
      AnalyticFourLineHorizontalSource (P := ℝ) :=
    fun p ↦ e.symm (p, 0)
  let f0 := f ∘ embed
  let z0 := z ∘ embed
  let a0 := a ∘ embed
  let b0 := b ∘ embed
  have hembed0 : embed 0 = 0 := by simp [embed, e]
  have hembedA : AnalyticAt ℝ embed 0 := by
    have hpair : AnalyticAt ℝ
        (fun p : AnalyticFourLineHorizontalFaceSource (P := ℝ) ↦
          (p, (0 : ℝ))) 0 :=
      analyticAt_id.prod analyticAt_const
    have hout : AnalyticAt ℝ e.symm
        ((fun p : AnalyticFourLineHorizontalFaceSource (P := ℝ) ↦
          (p, (0 : ℝ))) 0) :=
      e.symm.analyticAt _
    exact AnalyticAt.comp (g := e.symm)
      (f := fun p : AnalyticFourLineHorizontalFaceSource (P := ℝ) ↦
        (p, (0 : ℝ))) hout hpair
  have hembedT : Tendsto embed (nhds 0) (nhds 0) := by
    simpa only [hembed0] using hembedA.continuousAt.tendsto
  have hf0 : AnalyticAt ℝ f0 0 := by
    have hout : AnalyticAt ℝ f (embed 0) := by rw [hembed0]; exact hf
    exact hout.comp hembedA
  have hz0 : AnalyticAt ℝ z0 0 := by
    have hout : AnalyticAt ℝ z (embed 0) := by rw [hembed0]; exact hz
    exact hout.comp hembedA
  have ha0 : AnalyticAt ℝ a0 0 := by
    have hout : AnalyticAt ℝ a (embed 0) := by rw [hembed0]; exact ha
    exact hout.comp hembedA
  have hb0 : AnalyticAt ℝ b0 0 := by
    have hout : AnalyticAt ℝ b (embed 0) := by rw [hembed0]; exact hb
    exact hout.comp hembedA
  have hzEq0 : ∀ᶠ x in nhds 0,
      z0 x = a0 x * analyticFourLineHorizontalFacePrimaryGenerator x +
        b0 x * analyticFourLineHorizontalFaceOppositeGenerator x := by
    have hpull := hembedT.eventually hzEq
    filter_upwards [hpull] with x hx
    change z (e.symm (x, 0)) =
      a (e.symm (x, 0)) * analyticFourLineHorizontalFacePrimaryGenerator x +
        b (e.symm (x, 0)) *
          analyticFourLineHorizontalFaceOppositeGenerator x
    change z (e.symm (x, 0)) =
      a (e.symm (x, 0)) *
          analyticFourLinePrimaryGenerator (e.symm (x, 0)) +
        b (e.symm (x, 0)) *
          analyticFourLineOppositeGenerator (e.symm (x, 0)) at hx
    simpa only [e, analyticFourLinePrimaryGenerator_symm_faceZero,
      analyticFourLineOppositeGenerator_symm_faceZero] using hx
  have hrow0 : a0 0 ≠ 0 ∨ b0 0 ≠ 0 := by
    simpa only [a0, b0, Function.comp_apply, hembed0] using hrow
  have hzero0 : ∀ᶠ x in nhds 0, z0 x = 0 → f0 x = 0 := by
    have hpull := hembedT.eventually hzero
    filter_upwards [hpull] with x hx
    intro hzx
    apply hx
    · change analyticFourLineHorizontalCoordinate (e.symm (x, 0)) = 0
      simpa only [e] using
        analyticFourLineHorizontalCoordinate_symm_faceZero x
    · exact hzx
  obtain ⟨q0, hq0, hdiv0⟩ :=
    hlaw f0 z0 a0 b0 hf0 hz0 ha0 hb0 hzEq0 hrow0 hzero0
  let q : AnalyticFourLineHorizontalSource (P := ℝ) → ℝ :=
    fun x ↦ q0 (e x).1
  have hq : AnalyticAt ℝ q 0 := by
    have hinner : AnalyticAt ℝ
        (fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1) 0 :=
      analyticAt_fst.comp (e.analyticAt 0)
    have hinner0 : (fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦
        (e x).1) 0 = 0 := by simp [e]
    have hout : AnalyticAt ℝ q0
        ((fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1) 0) :=
      by rw [hinner0]; exact hq0
    exact AnalyticAt.comp (g := q0)
      (f := fun x : AnalyticFourLineHorizontalSource (P := ℝ) ↦ (e x).1)
        hout hinner
  let residual := f - z * q
  have hresidual : AnalyticAt ℝ residual 0 := hf.sub (hz.mul hq)
  have hresidualFace : ∀ᶠ p in nhds 0,
      residual (e.symm (p, 0)) = 0 := by
    filter_upwards [hdiv0] with p hp
    dsimp only [residual, Pi.sub_apply, Pi.mul_apply, q]
    have heq : embed p = e.symm (p, 0) := rfl
    have hqeq : (e (e.symm (p, 0))).1 = p := by simp
    rw [hqeq]
    change f0 p - z0 p * q0 p = 0
    rw [hp]
    ring
  obtain ⟨coeffY, hcoeffY, hresidualDiv⟩ :=
    exists_analyticAt_eq_equiv_lastCoordinate_mul_of_eventually_face_zero
      e hresidual hresidualFace
  refine ⟨coeffY, q, hcoeffY, hq, ?_⟩
  filter_upwards [hresidualDiv] with x hx
  change f x =
    analyticFourLineHorizontalCoordinate x * coeffY x + z x * q x
  change f x - z x * q x = (e x).2 * coeffY x at hx
  have hecoord : (e x).2 = analyticFourLineHorizontalCoordinate x := rfl
  rw [hecoord] at hx
  linarith

/-- Final compiled reduction: it is enough to establish the single explicit
normalized quadratic face-division law. -/
theorem analyticFourLineHorizontalReducedFaceDivisionLaw_of_normalizedPrimary
    (hlaw : AnalyticFourLineNormalizedPrimaryFaceDivisionLaw) :
    AnalyticFourLineHorizontalReducedFaceDivisionLaw :=
  analyticFourLineHorizontalReducedFaceDivisionLaw_of_facePrincipal
    (analyticFourLineHorizontalFacePrincipalDivisionLaw_of_normalizedPrimary
      hlaw)

end

end ProofProject
