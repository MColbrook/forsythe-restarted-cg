module
public import Krylov.SignedRecoveryHopf
public import Krylov.MixedPhysicalSelection
public import Krylov.MixedEulerRecipe
public import Krylov.MixedHopfPhysicalColumns
public import Krylov.SignedEulerPhysicalFamily

/-! The positive parameter selected from the crossing gives a physical
mixed-sign residual example at the prescribed degree. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed.Elevation
open Filter Set Polynomial Quartic
open ForsytheKrylov.SignedEuler ForsytheKrylov.SignedRecovery
open scoped Topology

theorem selected_columns {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (e q : ℝ) (ee : e≠0) (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0)
    (hs : PhysicalSlice p r B L Z A e q) :
    RealizesColumns (fun t ↦ splitCore B Z (e,t)) (fun t ↦ physicalExternal B (e,t))
      (fun _ ↦ scaleC p r e) (fun t ↦ physicalPhase p e t true) (fun t ↦ physicalPhase r e t false)
      (fun t ↦ columns p r B Z ((e,t),A (e,t))) q := by
  let v := (e,q)
  let a := A v
  let η := physicalExternal B v
  have hor (j) : η j = -(Quartic.h j.val).eval (parameters B v a) := physical_node B v a j
  constructor
  · intro b j hb hp hq
    have sep : (Quartic.h j.val).eval (parameters B v a)≠ -b := fun h ↦ hb (by
      change η j=b; rw [hor,h,neg_neg])
    have spatial := physical_spatial p r B Z v a j (-b) ee np nr sep
      (by simpa only [neg_neg] using hp) (by simpa only [neg_neg] using hq)
    simpa only [v,neg_neg,columns,ForsytheKrylov.SignedEuler.nodal,
      KrylovAnalysis.Mixed.Elevation.nodal] using spatial
  refine ⟨fun h j ↦ ?_,hor⟩
  have n : (physicalPhase p e q true).eval (η h)*(physicalPhase r e q false).eval (η h)≠0 := by
    rw [hs.physical.negativeLevel h]
    exact neg_ne_zero.mpr hs.physical.cpos.ne'
  exact physical_matrix p r B Z v a h j ee np nr hs.physical.externalDistinct
    (mul_ne_zero_iff.mp n).1 (mul_ne_zero_iff.mp n).2

theorem spectral_with_control {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (e q : ℝ) (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0)
    (sel : Selected p r B L Z A e q) :
    let ξ := fun t ↦ splitCore B Z (e,t)
    let η := fun t ↦ physicalExternal B (e,t)
    let c := fun _ : ℝ ↦ scaleC p r e
    let P := fun t ↦ physicalPhase p e t true
    let Q := fun t ↦ physicalPhase r e t false
    let H := fun t ↦ nodal (splitRemaining B L (e,t))
    let d := fun t ↦ columns p r B Z ((e,t),A (e,t))
    ∀ w, FamilyControl (show 4 ≤ 4+m by omega) ξ η c P Q H w q (-(d q).a) (d q).c →
      Nonempty (ForsytheKrylov.MixedRealization.SpectralData (4+m)) := by
  intro ξ η c P Q H d w u
  let fam := polynomialFamily p r B L Z A e q sel.physical
  have now := sel.physical.self_of_nhds
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := now.physical.mixed
  apply reduced_spectral (by omega : 4 ≤ 4+m) ξ η c P Q H d q w fam u now.analyticA sel.amplitudes
    ⟨Sum.inl i,hi⟩ ⟨Sum.inl j,hj⟩
    (sel.physical.mono fun t st ↦ selected_columns p r B L Z A e t sel.positive.ne' np nr st)
  intro K kA U V hU hV
  let shift (v : ℝ × (Fin 3 → ℝ)) := (q+v.1,v.2)
  have sh : AnalyticAt ℝ shift (0,0) := (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have shifted : AnalyticAt ℝ (K ∘ shift) (0,0) := kA.comp_of_eq sh (by simp [shift])
  have param : Tendsto (fun t : ℝ ↦ q+t) (𝓝 0) (𝓝 q) := by
    have h : Tendsto (fun t : ℝ ↦ q+t) (𝓝 0) (𝓝 (q+0)) := tendsto_const_nhds.add tendsto_id
    simpa only [add_zero] using h
  obtain ⟨δ,hd,T,hT,y,per,yd,vis⟩ := sel.periodic (K ∘ shift) shifted _ V (param.eventually hU) hV
  exact ⟨q+δ,hd,T,hT,y,per,yd,vis⟩

theorem spectral_at_crossing {m : ℕ} (p r : Fin m → ℝ) (B : BoundedNodes) (L Z : ScaledNodes m)
    (A : ℝ×ℝ → ℝ) (e q : ℝ) (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0)
    (sel : Selected p r B L Z A e q) :
    Nonempty (ForsytheKrylov.MixedRealization.SpectralData (4+m)) := by
  obtain ⟨w,⟨u⟩⟩ := exists_control (show 4 ≤ 4+m by omega) _ _ _ _ _ _ _ _ _
    (polynomialFamily p r B L Z A e q sel.physical)
  exact spectral_with_control p r B L Z A e q np nr sel w u

#print axioms spectral_at_crossing

end KrylovAnalysis.Mixed.Elevation
