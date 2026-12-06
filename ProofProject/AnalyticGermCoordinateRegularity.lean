module

public import ProofProject.AnalyticCoordinateHadamard
public import ProofProject.AnalyticLocalRingColon
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


/-!
# Domain and coordinate-prime facts for real-analytic germs

The analytic Hadamard lemma identifies the kernel of restriction to a
coordinate hyperplane.  Together with analytic continuation, this gives
the elementary regular-sequence facts needed by the four-line collision
ideal.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem realAnalyticGermAt_mul_eq_zero_imp
    (F G : RealAnalyticGermAt (0 : E)) (hFG : F * G = 0) :
    F = 0 ∨ G = 0 := by
  rcases F.property with ⟨f, hfCoe, hfA⟩
  rcases G.property with ⟨g, hgCoe, hgA⟩
  have hprodGerm :
      ((f * g : E → ℝ) : Filter.Germ (nhds (0 : E)) ℝ) = 0 := by
    calc
      ((f * g : E → ℝ) : Filter.Germ (nhds (0 : E)) ℝ) =
          (f : Filter.Germ (nhds (0 : E)) ℝ) *
            (g : Filter.Germ (nhds (0 : E)) ℝ) := rfl
      _ = F.1 * G.1 := by rw [hfCoe, hgCoe]
      _ = (F * G).1 := rfl
      _ = 0 := congrArg Subtype.val hFG
  have hprod : ∀ᶠ x in nhds (0 : E), f x * g x = 0 :=
    Filter.Germ.coe_eq.mp hprodGerm
  by_cases hF : F = 0
  · exact Or.inl hF
  right
  have hfNotZero : ¬∀ᶠ x in nhds (0 : E), f x = 0 := by
    intro hfZero
    apply hF
    apply Subtype.ext
    rw [← hfCoe]
    exact Filter.Germ.coe_eq.mpr hfZero
  have hlocal : ∀ᶠ x in nhds (0 : E),
      AnalyticAt ℝ f x ∧ AnalyticAt ℝ g x ∧ f x * g x = 0 := by
    filter_upwards [hfA.eventually_analyticAt, hgA.eventually_analyticAt, hprod]
      with x hfx hgx hzx
    exact ⟨hfx, hgx, hzx⟩
  rcases Metric.mem_nhds_iff.mp hlocal with ⟨ε, hε, hball⟩
  let U : Set E := Metric.ball 0 ε
  have hUmem : U ∈ nhds (0 : E) := Metric.ball_mem_nhds 0 hε
  have hex : ∃ x ∈ U, f x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hfNotZero
    filter_upwards [hUmem] with x hx
    exact h x hx
  rcases hex with ⟨x, hxU, hfx⟩
  have hxLocal := hball hxU
  have hgZeroAtX : ∀ᶠ y in nhds x, g y = 0 := by
    have hfNe : ∀ᶠ y in nhds x, f y ≠ 0 :=
      hxLocal.1.continuousAt.eventually_ne hfx
    have hUatX : U ∈ nhds x := Metric.isOpen_ball.mem_nhds hxU
    filter_upwards [hfNe, hUatX] with y hfy hyU
    exact (mul_eq_zero.mp (hball hyU).2.2).resolve_left hfy
  have hgOn : AnalyticOnNhd ℝ g U := fun y hy ↦ (hball hy).2.1
  have hgEq : EqOn g 0 U :=
    hgOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      Metric.isPreconnected_ball hxU hgZeroAtX
  apply Subtype.ext
  rw [← hgCoe]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hUmem] with y hy
  exact hgEq hy

instance realAnalyticGermAt_noZeroDivisors :
    NoZeroDivisors (RealAnalyticGermAt (0 : E)) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro F G hFG
    exact realAnalyticGermAt_mul_eq_zero_imp F G hFG

instance realAnalyticGermAt_nontrivial :
    Nontrivial (RealAnalyticGermAt (0 : E)) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have hval := congrArg Subtype.val h
  have hev : ∀ᶠ _x : E in nhds (0 : E), (0 : ℝ) = 1 :=
    Filter.Germ.coe_eq.mp hval
  rcases hev.exists with ⟨x, hx⟩
  norm_num at hx

instance realAnalyticGermAt_isDomain :
    IsDomain (RealAnalyticGermAt (0 : E)) :=
  NoZeroDivisors.to_isDomain _

/-- A nonzero first derivative prevents an analytic function germ from
being the zero germ. -/
theorem analyticGermOfFun_ne_zero_of_fderiv_ne_zero
    {f : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hD : fderiv ℝ f 0 ≠ 0) : analyticGermOfFun 0 f hf ≠ 0 := by
  intro hzero
  have hval := congrArg Subtype.val hzero
  have heq : f =ᶠ[nhds (0 : E)] (fun _ : E ↦ (0 : ℝ)) :=
    Filter.Germ.coe_eq.mp hval
  have hderiv := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) heq
  apply hD
  simpa using hderiv

theorem analyticGermOfContinuousLinearMap_ne_zero
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    analyticGermOfFun 0 L (L.analyticAt 0) ≠ 0 := by
  apply analyticGermOfFun_ne_zero_of_fderiv_ne_zero
  simpa only [L.fderiv] using hL

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Restriction of an analytic germ to the distinguished coordinate
hyperplane. -/
def analyticGermSliceLeft :
    RealAnalyticGermAt (0 : P × ℝ) →+* RealAnalyticGermAt (0 : P) where
  toFun F := ⟨F.1.sliceLeft, by
    rcases F.property with ⟨f, hfCoe, hfA⟩
    refine ⟨(fun p ↦ f (p, 0)), ?_, ?_⟩
    · rw [← hfCoe]
      rfl
    · have hmk : AnalyticAt ℝ (fun p : P ↦ (p, (0 : ℝ))) 0 :=
        analyticAt_id.prod analyticAt_const
      have hcomp : AnalyticAt ℝ
          (f ∘ (fun p : P ↦ (p, (0 : ℝ)))) 0 :=
        AnalyticAt.comp (g := f) (f := fun p : P ↦ (p, (0 : ℝ))) hfA hmk
      change AnalyticAt ℝ (f ∘ (fun p : P ↦ (p, (0 : ℝ)))) 0
      exact hcomp⟩
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' F G := by
    rcases F.property with ⟨f, hfCoe, hfA⟩
    rcases G.property with ⟨g, hgCoe, hgA⟩
    apply Subtype.ext
    change (F.1 * G.1).sliceLeft = F.1.sliceLeft * G.1.sliceLeft
    rw [← hfCoe, ← hgCoe]
    rfl
  map_zero' := by
    apply Subtype.ext
    rfl
  map_add' F G := by
    rcases F.property with ⟨f, hfCoe, hfA⟩
    rcases G.property with ⟨g, hgCoe, hgA⟩
    apply Subtype.ext
    change (F.1 + G.1).sliceLeft = F.1.sliceLeft + G.1.sliceLeft
    rw [← hfCoe, ← hgCoe]
    rfl

/-- Germ of the distinguished scalar coordinate. -/
def analyticLastCoordinateGerm : RealAnalyticGermAt (0 : P × ℝ) :=
  analyticGermOfFun 0 (fun x : P × ℝ ↦ x.2) analyticAt_snd

@[simp]
theorem analyticGermSliceLeft_lastCoordinate :
    analyticGermSliceLeft (P := P) analyticLastCoordinateGerm = 0 := by
  apply Subtype.ext
  rfl

/-- Analytic Hadamard division identifies restriction-kernel with the
principal ideal generated by the distinguished coordinate. -/
theorem analyticGermSliceLeft_ker_eq_span_lastCoordinate :
    RingHom.ker (analyticGermSliceLeft (P := P)) =
      Ideal.span ({analyticLastCoordinateGerm (P := P)} :
        Set (RealAnalyticGermAt (0 : P × ℝ))) := by
  apply le_antisymm
  · intro F hF
    rcases F.property with ⟨f, hfCoe, hfA⟩
    have hres := congrArg Subtype.val
      (RingHom.mem_ker.mp hF)
    have hface : ∀ᶠ p in nhds (0 : P), f (p, 0) = 0 := by
      apply Filter.Germ.coe_eq.mp
      change F.1.sliceLeft = 0 at hres
      rw [← hfCoe] at hres
      exact hres
    obtain ⟨q, hqA, hdiv⟩ :=
      exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hfA hface
    let Q : RealAnalyticGermAt (0 : P × ℝ) :=
      analyticGermOfFun 0 q hqA
    have hEq : F = analyticLastCoordinateGerm * Q := by
      apply Subtype.ext
      rw [← hfCoe]
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [hdiv] with x hx
      exact hx
    exact Ideal.mem_span_singleton.mpr ⟨Q, hEq⟩
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl
    exact RingHom.mem_ker.mpr analyticGermSliceLeft_lastCoordinate

instance analyticGermSpanLastCoordinate_isPrime :
    (Ideal.span ({analyticLastCoordinateGerm (P := P)} :
      Set (RealAnalyticGermAt (0 : P × ℝ)))).IsPrime := by
  rw [← analyticGermSliceLeft_ker_eq_span_lastCoordinate]
  exact RingHom.ker_isPrime _

/-! ## An arbitrary split scalar coordinate -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Restrict an analytic germ to the zero face of the scalar coordinate
which a continuous linear equivalence puts last. -/
def analyticGermSliceEquiv (e : E' ≃L[ℝ] P × ℝ) :
    RealAnalyticGermAt (0 : E') →+* RealAnalyticGermAt (0 : P) where
  toFun F := by
    let insert : P → E' := fun p ↦ e.symm (p, 0)
    have hinsert0 : insert 0 = 0 := by simp [insert]
    have hinsertA : AnalyticAt ℝ insert 0 := by
      have hmk : AnalyticAt ℝ (fun p : P ↦ (p, (0 : ℝ))) 0 :=
        analyticAt_id.prod analyticAt_const
      change AnalyticAt ℝ (e.symm ∘ fun p : P ↦ (p, (0 : ℝ))) 0
      exact AnalyticAt.comp
        (f := fun p : P ↦ (p, (0 : ℝ))) (g := e.symm)
          (e.symm.analyticAt ((0 : P), (0 : ℝ))) hmk
    have hinsertT : Tendsto insert (nhds (0 : P)) (nhds (0 : E')) := by
      simpa only [hinsert0] using hinsertA.continuousAt.tendsto
    refine ⟨F.1.compTendsto insert hinsertT, ?_⟩
    rcases F.property with ⟨f, hfCoe, hfA⟩
    refine ⟨f ∘ insert, ?_, ?_⟩
    · rw [← hfCoe]
      rfl
    · have hout : AnalyticAt ℝ f (insert 0) := by
        rw [hinsert0]
        exact hfA
      exact hout.comp hinsertA
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' F G := by
    apply Subtype.ext
    let insert : P → E' := fun p ↦ e.symm (p, 0)
    have hinsertT : Tendsto insert (nhds (0 : P)) (nhds (0 : E')) := by
      have hA : AnalyticAt ℝ insert 0 := by
        have hmk : AnalyticAt ℝ (fun p : P ↦ (p, (0 : ℝ))) 0 :=
          analyticAt_id.prod analyticAt_const
        change AnalyticAt ℝ (e.symm ∘ fun p : P ↦ (p, (0 : ℝ))) 0
        exact AnalyticAt.comp
          (f := fun p : P ↦ (p, (0 : ℝ))) (g := e.symm)
            (e.symm.analyticAt ((0 : P), (0 : ℝ))) hmk
      have hi0 : insert 0 = 0 := by simp [insert]
      simpa only [hi0] using hA.continuousAt.tendsto
    change (F.1 * G.1).compTendsto insert hinsertT =
      F.1.compTendsto insert hinsertT * G.1.compTendsto insert hinsertT
    induction F.1 using Filter.Germ.inductionOn with
    | _ f =>
      induction G.1 using Filter.Germ.inductionOn with
      | _ g => rfl
  map_zero' := by
    apply Subtype.ext
    rfl
  map_add' F G := by
    apply Subtype.ext
    let insert : P → E' := fun p ↦ e.symm (p, 0)
    have hinsertT : Tendsto insert (nhds (0 : P)) (nhds (0 : E')) := by
      have hA : AnalyticAt ℝ insert 0 := by
        have hmk : AnalyticAt ℝ (fun p : P ↦ (p, (0 : ℝ))) 0 :=
          analyticAt_id.prod analyticAt_const
        change AnalyticAt ℝ (e.symm ∘ fun p : P ↦ (p, (0 : ℝ))) 0
        exact AnalyticAt.comp
          (f := fun p : P ↦ (p, (0 : ℝ))) (g := e.symm)
            (e.symm.analyticAt ((0 : P), (0 : ℝ))) hmk
      have hi0 : insert 0 = 0 := by simp [insert]
      simpa only [hi0] using hA.continuousAt.tendsto
    change (F.1 + G.1).compTendsto insert hinsertT =
      F.1.compTendsto insert hinsertT + G.1.compTendsto insert hinsertT
    induction F.1 using Filter.Germ.inductionOn with
    | _ f =>
      induction G.1 using Filter.Germ.inductionOn with
      | _ g => rfl

/-- Germ of the scalar coordinate which `e` puts last. -/
def analyticEquivLastCoordinateGerm (e : E' ≃L[ℝ] P × ℝ) :
    RealAnalyticGermAt (0 : E') :=
  analyticGermOfFun 0 (fun x : E' ↦ (e x).2)
    (analyticAt_snd.comp (e.analyticAt 0))

theorem analyticEquivLastCoordinateGerm_ne_zero
    (e : E' ≃L[ℝ] P × ℝ) :
    analyticEquivLastCoordinateGerm e ≠ 0 := by
  apply analyticGermOfFun_ne_zero_of_fderiv_ne_zero
  let L : E' →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp e.toContinuousLinearMap
  have hfd : fderiv ℝ (fun x : E' ↦ (e x).2) 0 = L := by
    exact L.fderiv
  intro hD
  rw [hfd] at hD
  have hv := congrFun (congrArg DFunLike.coe hD) (e.symm (0, 1))
  simp [L] at hv

@[simp]
theorem analyticGermSliceEquiv_lastCoordinate
    (e : E' ≃L[ℝ] P × ℝ) :
    analyticGermSliceEquiv e (analyticEquivLastCoordinateGerm e) = 0 := by
  apply Subtype.ext
  change ((fun p : P ↦ (e (e.symm (p, 0))).2) :
    Filter.Germ (nhds (0 : P)) ℝ) = 0
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [] with p
  simp

/-- The kernel of restriction along any split scalar coordinate is its
principal analytic-germ ideal. -/
theorem analyticGermSliceEquiv_ker_eq_span_lastCoordinate
    (e : E' ≃L[ℝ] P × ℝ) :
    RingHom.ker (analyticGermSliceEquiv e) =
      Ideal.span ({analyticEquivLastCoordinateGerm e} :
        Set (RealAnalyticGermAt (0 : E'))) := by
  apply le_antisymm
  · intro F hF
    rcases F.property with ⟨f, hfCoe, hfA⟩
    have hres := RingHom.mem_ker.mp hF
    have hresVal := congrArg Subtype.val hres
    let insert : P → E' := fun p ↦ e.symm (p, 0)
    have hinsertT : Tendsto insert (nhds (0 : P)) (nhds (0 : E')) := by
      have hA : AnalyticAt ℝ insert 0 := by
        dsimp only [insert]
        have hmk : AnalyticAt ℝ (fun p : P ↦ (p, (0 : ℝ))) 0 :=
          analyticAt_id.prod analyticAt_const
        change AnalyticAt ℝ (e.symm ∘ fun p : P ↦ (p, (0 : ℝ))) 0
        exact AnalyticAt.comp
          (f := fun p : P ↦ (p, (0 : ℝ))) (g := e.symm)
            (e.symm.analyticAt ((0 : P), (0 : ℝ))) hmk
      have hi0 : insert 0 = 0 := by simp [insert]
      simpa only [hi0] using hA.continuousAt.tendsto
    have hresVal' : F.1.compTendsto insert hinsertT = 0 := by
      calc
        F.1.compTendsto insert hinsertT =
            (analyticGermSliceEquiv e F).1 := by rfl
        _ = 0 := hresVal
    have hfcomp := congrArg
      (fun H : Filter.Germ (nhds (0 : E')) ℝ ↦
        H.compTendsto insert hinsertT) hfCoe
    have hfcomp' :
        ((f ∘ fun p : P ↦ e.symm (p, 0)) :
          Filter.Germ (nhds (0 : P)) ℝ) =
            F.1.compTendsto insert hinsertT := by
      simpa only [Filter.Germ.coe_compTendsto,
        insert] using hfcomp
    have hface : ∀ᶠ p in nhds (0 : P), f (e.symm (p, 0)) = 0 := by
      exact Filter.Germ.coe_eq.mp (hfcomp'.trans hresVal')
    obtain ⟨q, hqA, hdiv⟩ :=
      exists_analyticAt_eq_equiv_lastCoordinate_mul_of_eventually_face_zero
        e hfA hface
    let Q : RealAnalyticGermAt (0 : E') := analyticGermOfFun 0 q hqA
    have hEq : F = analyticEquivLastCoordinateGerm e * Q := by
      apply Subtype.ext
      rw [← hfCoe]
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [hdiv] with x hx
      exact hx
    exact Ideal.mem_span_singleton.mpr ⟨Q, hEq⟩
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl
    exact RingHom.mem_ker.mpr (analyticGermSliceEquiv_lastCoordinate e)

instance analyticGermSpanEquivLastCoordinate_isPrime
    (e : E' ≃L[ℝ] P × ℝ) :
    (Ideal.span ({analyticEquivLastCoordinateGerm e} :
      Set (RealAnalyticGermAt (0 : E')))).IsPrime := by
  rw [← analyticGermSliceEquiv_ker_eq_span_lastCoordinate e]
  exact RingHom.ker_isPrime _

/-! ## Two split scalar coordinates -/

/-- Germ of the penultimate scalar coordinate in an equivalence with
`(P × ℝ) × ℝ`. -/
def analyticEquivMiddleCoordinateGerm
    (e : E' ≃L[ℝ] (P × ℝ) × ℝ) :
    RealAnalyticGermAt (0 : E') :=
  analyticGermOfFun 0 (fun x : E' ↦ (e x).1.2)
    (analyticAt_snd.comp (analyticAt_fst.comp (e.analyticAt 0)))

/-- Simultaneous restriction to the codimension-two coordinate plane. -/
def analyticGermSlicePairEquiv
    (e : E' ≃L[ℝ] (P × ℝ) × ℝ) :
    RealAnalyticGermAt (0 : E') →+* RealAnalyticGermAt (0 : P) :=
  (analyticGermSliceLeft (P := P)).comp (analyticGermSliceEquiv e)

@[simp]
theorem analyticGermSliceEquiv_middleCoordinate
    (e : E' ≃L[ℝ] (P × ℝ) × ℝ) :
    analyticGermSliceEquiv e (analyticEquivMiddleCoordinateGerm e) =
      analyticLastCoordinateGerm := by
  apply Subtype.ext
  change ((fun q : P × ℝ ↦ (e (e.symm (q, 0))).1.2) :
      Filter.Germ (nhds (0 : P × ℝ)) ℝ) =
    ((fun q : P × ℝ ↦ q.2) :
      Filter.Germ (nhds (0 : P × ℝ)) ℝ)
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [] with q
  simp

/-- Restricting both split coordinates has kernel exactly their generated
ideal.  In particular, every such analytic coordinate-plane ideal is
prime and radical. -/
theorem analyticGermSlicePairEquiv_ker_eq_span_coordinates
    (e : E' ≃L[ℝ] (P × ℝ) × ℝ) :
    RingHom.ker (analyticGermSlicePairEquiv e) =
      Ideal.span ({analyticEquivMiddleCoordinateGerm e,
        analyticEquivLastCoordinateGerm e} :
          Set (RealAnalyticGermAt (0 : E'))) := by
  apply le_antisymm
  · intro F hF
    let faceF : RealAnalyticGermAt (0 : P × ℝ) :=
      analyticGermSliceEquiv e F
    have hfaceKer : faceF ∈ RingHom.ker
        (analyticGermSliceLeft (P := P)) := by
      exact RingHom.mem_ker.mpr (RingHom.mem_ker.mp hF)
    have hfaceSpan : faceF ∈
        Ideal.span ({analyticLastCoordinateGerm} :
          Set (RealAnalyticGermAt (0 : P × ℝ))) := by
      rw [← analyticGermSliceLeft_ker_eq_span_lastCoordinate]
      exact hfaceKer
    rw [Ideal.mem_span_singleton] at hfaceSpan
    obtain ⟨Kface, hKface⟩ := hfaceSpan
    rcases Kface.property with ⟨k, hkCoe, hkA⟩
    let kFull : E' → ℝ := fun x ↦ k (e x).1
    have hkFullA : AnalyticAt ℝ kFull 0 := by
      have hinner : AnalyticAt ℝ (fun x : E' ↦ (e x).1) 0 :=
        analyticAt_fst.comp (e.analyticAt 0)
      have hout : AnalyticAt ℝ k ((fun x : E' ↦ (e x).1) 0) := by
        simpa using hkA
      exact AnalyticAt.comp (f := fun x : E' ↦ (e x).1)
        (g := k) hout hinner
    let Kfull : RealAnalyticGermAt (0 : E') :=
      analyticGermOfFun 0 kFull hkFullA
    have hsliceK : analyticGermSliceEquiv e Kfull = Kface := by
      apply Subtype.ext
      rw [← hkCoe]
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [] with q
      simp [Kfull, kFull]
    let residual : RealAnalyticGermAt (0 : E') :=
      F - analyticEquivMiddleCoordinateGerm e * Kfull
    have hresidualKer : residual ∈ RingHom.ker
        (analyticGermSliceEquiv e) := by
      apply RingHom.mem_ker.mpr
      dsimp only [residual]
      rw [map_sub, map_mul]
      rw [analyticGermSliceEquiv_middleCoordinate, hsliceK]
      exact sub_eq_zero.mpr hKface
    have hresidualSpan : residual ∈
        Ideal.span ({analyticEquivLastCoordinateGerm e} :
          Set (RealAnalyticGermAt (0 : E'))) := by
      rw [← analyticGermSliceEquiv_ker_eq_span_lastCoordinate]
      exact hresidualKer
    rw [Ideal.mem_span_singleton] at hresidualSpan
    obtain ⟨Q, hQ⟩ := hresidualSpan
    rw [Ideal.mem_span_pair]
    refine ⟨Kfull, Q, ?_⟩
    change Kfull * analyticEquivMiddleCoordinateGerm e +
        Q * analyticEquivLastCoordinateGerm e = F
    calc
      Kfull * analyticEquivMiddleCoordinateGerm e +
          Q * analyticEquivLastCoordinateGerm e =
        analyticEquivMiddleCoordinateGerm e * Kfull +
          analyticEquivLastCoordinateGerm e * Q := by ring
      _ = F := by rw [← hQ]; ring
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with hz | hz
    · subst z
      apply RingHom.mem_ker.mpr
      change analyticGermSliceLeft
        (analyticGermSliceEquiv e
          (analyticEquivMiddleCoordinateGerm e)) = 0
      rw [analyticGermSliceEquiv_middleCoordinate]
      exact analyticGermSliceLeft_lastCoordinate
    · subst z
      apply RingHom.mem_ker.mpr
      change analyticGermSliceLeft
        (analyticGermSliceEquiv e
          (analyticEquivLastCoordinateGerm e)) = 0
      rw [analyticGermSliceEquiv_lastCoordinate]
      exact map_zero _

instance analyticGermSpanEquivCoordinatePair_isPrime
    (e : E' ≃L[ℝ] (P × ℝ) × ℝ) :
    (Ideal.span ({analyticEquivMiddleCoordinateGerm e,
      analyticEquivLastCoordinateGerm e} :
        Set (RealAnalyticGermAt (0 : E')))).IsPrime := by
  rw [← analyticGermSlicePairEquiv_ker_eq_span_coordinates e]
  exact RingHom.ker_isPrime _

end

end ProofProject
