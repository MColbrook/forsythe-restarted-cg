module

public import ProofProject.AnalyticMonicQuadraticPreparation

@[expose] public section


/-!
# Transfer between the four-line product coordinates and `Fin 4`

The companion/preparation argument is most convenient in the coordinate
space `Fin 4 → ℝ`. This module gives the explicit continuous linear
equivalences with the product coordinates used by the public four-line
division boundary and transports the resulting division law back to that
boundary.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

set_option maxHeartbeats 1000000

/-- Product coordinates `(p,c,d)` as a three-vector. -/
noncomputable def analyticFourLineRealBaseFinThreeEquiv :
    AnalyticFourLineHorizontalFaceBase ℝ ≃L[ℝ] (Fin 3 → ℝ) :=
  ({
    toFun := fun u ↦ ![u.1.1, u.1.2, u.2]
    invFun := fun u ↦ ((u 0, u 1), u 2)
    left_inv := by intro u; rfl
    right_inv := by
      intro u
      funext i
      fin_cases i <;> rfl
    map_add' := by
      intro u v
      funext i
      fin_cases i <;> rfl
    map_smul' := by
      intro c u
      funext i
      fin_cases i <;> rfl
  } : AnalyticFourLineHorizontalFaceBase ℝ ≃ₗ[ℝ]
      (Fin 3 → ℝ)).toContinuousLinearEquiv

/-- Product coordinates `(p,c,d,b)` as a four-vector. -/
noncomputable def analyticFourLineRealSourceFinFourEquiv :
    (AnalyticFourLineHorizontalFaceBase ℝ × ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  ({
    toFun := fun x ↦ ![x.1.1.1, x.1.1.2, x.1.2, x.2]
    invFun := fun x ↦ (((x 0, x 1), x 2), x 3)
    left_inv := by intro x; rfl
    right_inv := by
      intro x
      funext i
      fin_cases i <;> rfl
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> rfl
    map_smul' := by
      intro c x
      funext i
      fin_cases i <;> rfl
  } : (AnalyticFourLineHorizontalFaceBase ℝ × ℝ) ≃ₗ[ℝ]
      (Fin 4 → ℝ)).toContinuousLinearEquiv

@[simp]
theorem analyticFourLineRealBaseFinThreeEquiv_apply
    (u : AnalyticFourLineHorizontalFaceBase ℝ) :
    analyticFourLineRealBaseFinThreeEquiv u =
      ![u.1.1, u.1.2, u.2] := rfl

@[simp]
theorem analyticFourLineRealBaseFinThreeEquiv_symm_apply
    (u : Fin 3 → ℝ) :
    analyticFourLineRealBaseFinThreeEquiv.symm u =
      ((u 0, u 1), u 2) := rfl

@[simp]
theorem analyticFourLineRealSourceFinFourEquiv_apply
    (x : AnalyticFourLineHorizontalFaceBase ℝ × ℝ) :
    analyticFourLineRealSourceFinFourEquiv x =
      ![x.1.1.1, x.1.1.2, x.1.2, x.2] := rfl

@[simp]
theorem analyticFourLineRealSourceFinFourEquiv_symm_apply
    (x : Fin 4 → ℝ) :
    analyticFourLineRealSourceFinFourEquiv.symm x =
      (((x 0, x 1), x 2), x 3) := rfl

@[simp]
theorem finFourBase_realSourceFinFourEquiv
    (x : AnalyticFourLineHorizontalFaceBase ℝ × ℝ) :
    finFourBase (analyticFourLineRealSourceFinFourEquiv x) =
      analyticFourLineRealBaseFinThreeEquiv x.1 := by
  funext i
  fin_cases i <;> rfl

/-- The `Fin 4` spelling of division by the variable four-line quadratic.
This is the output boundary for analytic preparation before the explicit
coordinate transfer below. -/
def AnalyticFinFourVariableQuadraticDivisionLaw : Prop :=
  ∀ (f t : (Fin 4 → ℝ) → ℝ),
    AnalyticAt ℝ f 0 →
    AnalyticAt ℝ t 0 →
    ∃ (q : (Fin 4 → ℝ) → ℝ) (r0 r1 : (Fin 3 → ℝ) → ℝ),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ r0 0 ∧
        AnalyticAt ℝ r1 0 ∧
        ∀ᶠ x in nhds (0 : Fin 4 → ℝ),
          f x =
            (x 3 ^ 2 - (x 1 + x 2) * x 3 +
              t x * x 1 * x 2) * q x +
            r0 (finFourBase x) + x 3 * r1 (finFourBase x)

/-- The explicit coordinate equivalence transports the `Fin 4` preparation
result to the public product-coordinate monic-quadratic law. -/
theorem analyticFourLineMonicQuadraticDivisionLawFor_real_of_finFour
    (hdivision : AnalyticFinFourVariableQuadraticDivisionLaw) :
    AnalyticFourLineMonicQuadraticDivisionLawFor ℝ := by
  intro f t hf ht
  let e := analyticFourLineRealSourceFinFourEquiv
  let eBase := analyticFourLineRealBaseFinThreeEquiv
  let f' : (Fin 4 → ℝ) → ℝ := f ∘ e.symm
  let t' : (Fin 4 → ℝ) → ℝ := t ∘ e.symm
  have hf' : AnalyticAt ℝ f' 0 := by
    have hout : AnalyticAt ℝ f (e.symm 0) := by
      simpa only [map_zero] using hf
    exact hout.comp (e.symm.analyticAt 0)
  have ht' : AnalyticAt ℝ t' 0 := by
    have hout : AnalyticAt ℝ t (e.symm 0) := by
      simpa only [map_zero] using ht
    exact hout.comp (e.symm.analyticAt 0)
  obtain ⟨q', r0', r1', hq', hr0', hr1', hdecomp⟩ :=
    hdivision f' t' hf' ht'
  let q : AnalyticFourLineHorizontalFaceBase ℝ × ℝ → ℝ :=
    q' ∘ e
  let r0 : AnalyticFourLineHorizontalFaceBase ℝ → ℝ :=
    r0' ∘ eBase
  let r1 : AnalyticFourLineHorizontalFaceBase ℝ → ℝ :=
    r1' ∘ eBase
  have hq : AnalyticAt ℝ q 0 := by
    have hout : AnalyticAt ℝ q' (e 0) := by
      simpa only [map_zero] using hq'
    exact hout.comp (e.analyticAt 0)
  have hr0 : AnalyticAt ℝ r0 0 := by
    have hout : AnalyticAt ℝ r0' (eBase 0) := by
      simpa only [map_zero] using hr0'
    exact hout.comp (eBase.analyticAt 0)
  have hr1 : AnalyticAt ℝ r1 0 := by
    have hout : AnalyticAt ℝ r1' (eBase 0) := by
      simpa only [map_zero] using hr1'
    exact hout.comp (eBase.analyticAt 0)
  refine ⟨q, r0, r1, hq, hr0, hr1, ?_⟩
  have heT : Tendsto e (nhds 0) (nhds 0) := by
    have hc : Tendsto e (nhds 0) (nhds (e 0)) := e.continuousAt
    rw [e.map_zero] at hc
    exact hc
  have hpull := heT.eventually hdecomp
  filter_upwards [hpull] with x hx
  dsimp only [f', t', q, r0, r1, Function.comp_apply] at hx ⊢
  rw [e.symm_apply_apply] at hx
  simpa [e, eBase, analyticFourLineVariableQuadratic, finFourBase] using hx

end

end ProofProject
