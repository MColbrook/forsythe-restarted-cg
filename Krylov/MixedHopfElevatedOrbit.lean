module
public import Krylov.MixedHopfElevatedField

@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic ProofProject Filter Set
open scoped Topology

variable {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)

/-- A transverse crossing on a regular normalized phase family produces
periodic solutions of the enlarged nonlinear reduced equation. -/
theorem periodic_along (W : ℝ → (ℝ×ℝ)×ℝ) (wa : AnalyticAt ℝ W 0)
    (good : ∀ᶠ t in 𝓝 (0:ℝ), RegularCrossing p r B Z (W t).1 (W t).2 ∧
      normalized equilibrium p r B Z (W t)=0 ∧ ColumnGerm p r B Z (W t) ∧
      ∀ j : Fin 2, AnalyticAt ℝ (fun w : (ℝ×ℝ)×ℝ => (h j.val).eval (parameters B w.1 w.2)) (W t))
    (hc : normalized crossing p r B Z (W 0)=0)
    (hspeed : deriv (fun t => normalized crossing p r B Z (W t)) 0 ≠ 0)
    (K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (hk : AnalyticAt ℝ K (0,0))
    (U : Set ℝ) (V : Set (Fin 6 → ℝ)) (hu : U∈𝓝 0) (hv : V∈𝓝 0) :
    ∃ δ∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
      (∀ t, y t∈V ∧ HasDerivAt y (secondOrder (ColumnData.force (columns p r B Z (W δ)))
        (fun z => K (δ,z)) (y t)) t) ∧ y 0 0≠y (T/2) 0 := by
  let D := fun t => columns p r B Z (W t)
  let F := fun x : ℝ × (Fin 6 → ℝ) => secondOrder (ColumnData.force (D x.1)) (fun z => K (x.1,z)) x.2
  let T := fun t => normalized tr p r B Z (W t)
  let C := fun t => normalized determinant2 p r B Z (W t)
  let Δ := fun t => normalized discriminant p r B Z (W t)
  let I := fun t => J p r B Z (W t)
  obtain ⟨reg₀,eq₀,germ₀,nodes₀⟩ := good.self_of_nhds
  have disc (t) : Δ t=(T t)^2-4*C t := evalDiscriminant _ _ _ _ _
  have cross (t) : normalized crossing p r B Z (W t)=scalarHopfFunctionalFromTheta (T t) (C t) := evalCrossing _ _ _ _ _
  have trA : AnalyticAt ℝ T 0 := reg₀.2.2.2.2.comp (f:=W) wa
  have dA : AnalyticAt ℝ Δ 0 := reg₀.2.2.2.1.comp (f:=W) wa
  have cA : AnalyticAt ℝ C 0 := by
    have ident : C=fun t => ((T t)^2-Δ t)/4 := by funext t; rw [disc]; ring
    rw [ident]
    exact ((trA.pow 2).sub dA).div analyticAt_const (by norm_num)
  have projectAt (j : Fin 6) (d : ℝ × (Fin 6 → ℝ)) :
      AnalyticAt ℝ (fun x : ℝ × (Fin 6 → ℝ) => x.2 j) d :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6 => ℝ) j).analyticAt d.2).comp analyticAt_snd
  have pos (j : Fin 6) := projectAt j (0,0)
  have fa := columns_analytic p r B Z (W 0) (wa.comp (f:=Prod.fst) (analyticAt_fst : AnalyticAt ℝ Prod.fst ((0:ℝ),(0:Fin 6 → ℝ))))
    rfl (fun j => pos (left j)) rfl reg₀ germ₀ nodes₀
  have pp : AnalyticAt ℝ (fun x : ℝ × (Fin 6 → ℝ) => posPart x.2) (0,0) :=
    analyticAt_pi_iff.mpr (fun j => pos (left j))
  have ka := hk.comp (f:=fun x : ℝ × (Fin 6 → ℝ) => (x.1,posPart x.2)) (analyticAt_fst.prod pp)
  have fieldA : AnalyticAt ℝ F (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro j
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective j
    cases i with
    | inl i =>
      change AnalyticAt ℝ (fun x : ℝ × (Fin 6 → ℝ) => secondOrder (ColumnData.force (D x.1)) (fun z => K (x.1,z)) x.2 (left i)) _
      simp only [secondOrder,combine_left]; exact pos (right i)
    | inr i =>
      change AnalyticAt ℝ (fun x : ℝ × (Fin 6 → ℝ) => secondOrder (ColumnData.force (D x.1)) (fun z => K (x.1,z)) x.2 (right i)) _
      simp only [secondOrder,combine_right]
      exact ((pos (right i)).add (analyticAt_pi_iff.mp fa i)).add
        ((analyticAt_pi_iff.mp ka i).mul ((pos (right 0)).pow 2))
  have fzero : ∀ᶠ t in 𝓝 (0:ℝ), F (t,0)=0 := by
    filter_upwards [good] with t gt
    have he := ColumnData.zero _ (columns_regular p r B Z (W t) gt.1 gt.2.1 gt.2.2.1)
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
    cases j with
    | inl j => exact combine_left _ _ _
    | inr j =>
      rw [show F (t,0) (right j)=_ from combine_right _ _ _]
      change 0+ColumnData.force (columns p r B Z (W t)) 0 j+K (t,0) j*(0:ℝ)^2=0
      simp [he]
  have localK : ∀ᶠ t in 𝓝 (0:ℝ), AnalyticAt ℝ K (t,0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hk.eventually_analyticAt
  have der : ∀ᶠ t in 𝓝 (0:ℝ),HasFDerivAt (fun z => F (t,z)) (companion (I t)).toLin'.toContinuousLinearMap 0 := by
    filter_upwards [good,localK] with t gt kt
    have pq (j : Fin 3) : AnalyticAt ℝ (fun z : Fin 3 → ℝ => z j) 0 :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) j).analyticAt (0 : Fin 3 → ℝ)
    have an := columns_analytic p r B Z (W t) (W:=fun _ : Fin 3 → ℝ => W t) analyticAt_const
      rfl pq rfl gt.1 gt.2.2.1 gt.2.2.2
    have dh := ColumnData.hasFDerivAt _ (columns_regular p r B Z (W t) gt.1 gt.2.1 gt.2.2.1) an.differentiableAt
    rw [columns_jac] at dh
    exact secondOrder_derivative (I t) dh (kt.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  have eqchar : ∀ᶠ t in 𝓝 (0:ℝ), (companion (I t)).charpoly=scalarHopfExpectedCharpoly 3 (T t) (C t) := by
    filter_upwards [good] with t gt
    exact expected_from_factor _ _ _ (characteristicFactor p r B Z (W t) gt.1 gt.2.1)
  have rows := balanced p r B Z (W 0) reg₀ eq₀
  exact periodic_from_force F I T C fieldA fzero der rows.2.1 rows.2.2 eqchar trA cA
    ((disc 0).symm.trans_lt reg₀.1) ((cross 0).symm.trans hc)
    (by rw [←funext cross]; exact hspeed) U V hu hv

end KrylovAnalysis.Mixed.Elevation
