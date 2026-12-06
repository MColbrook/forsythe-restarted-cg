module

public import ProofProject.ImplicitZeroBranch
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module

@[expose] public section


/-!
# Local normalized real Hopf eigenpair branches

The two real eigenvector equations have a two-dimensional scale/phase
kernel, so adjoining two normalization equations to `(u,v)` alone would be
overdetermined.  The square bordered system instead treats
`(sigma, omega, u, v)` as the implicit state.  At a semisimple simple Hopf
pair its state derivative is invertible: the spectral columns span the
scale/phase kernel, while the two fixed gauges remove that kernel.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- The real two-vector operator for an eigenvalue `sigma + i omega`. -/
def realHopfPairOperator
    (A : E →L[ℝ] E) (sigma omega : ℝ) :
    (E × E) →L[ℝ] (E × E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        (A x.1 - sigma • x.1 + omega • x.2,
          A x.2 - omega • x.1 - sigma • x.2)
      map_add' := by
        intro x y
        ext <;> simp <;> module
      map_smul' := by
        intro c x
        ext <;> simp <;> module }

@[simp]
theorem realHopfPairOperator_apply
    (A : E →L[ℝ] E) (sigma omega : ℝ) (x : E × E) :
    realHopfPairOperator A sigma omega x =
      (A x.1 - sigma • x.1 + omega • x.2,
        A x.2 - omega • x.1 - sigma • x.2) := by
  rfl

/-- Scale direction of a real Hopf pair. -/
def realHopfScaleDirection (u v : E) : E × E := (u, v)

/-- Phase direction of a real Hopf pair. -/
def realHopfPhaseDirection (u v : E) : E × E := (-v, u)

/-- State space of the square bordered eigenpair problem. -/
abbrev RealHopfEigenpairState (E : Type*) := (ℝ × ℝ) × (E × E)

/-- Output space of the square bordered eigenpair problem. -/
abbrev RealHopfEigenpairOutput (E : Type*) := (E × E) × (ℝ × ℝ)

/-- State derivative of the bordered eigenpair equation at the base pair. -/
def realHopfEigenpairBorderedLinearization
    (B : (E × E) →L[ℝ] (E × E))
    (u₀ v₀ : E) (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ) :
    RealHopfEigenpairState E →L[ℝ] RealHopfEigenpairOutput E :=
  let kScale := realHopfScaleDirection u₀ v₀
  let kPhase := realHopfPhaseDirection u₀ v₀
  LinearMap.toContinuousLinearMap
    { toFun := fun dx =>
        (B dx.2 - dx.1.1 • kScale - dx.1.2 • kPhase,
          (ψ₁ dx.2, ψ₂ dx.2))
      map_add' := by
        intro x y
        ext <;> simp [kScale, kPhase] <;> module
      map_smul' := by
        intro c x
        ext <;> simp [kScale, kPhase] <;> module }

@[simp]
theorem realHopfEigenpairBorderedLinearization_apply
    (B : (E × E) →L[ℝ] (E × E))
    (u₀ v₀ : E) (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (dx : RealHopfEigenpairState E) :
    realHopfEigenpairBorderedLinearization B u₀ v₀ ψ₁ ψ₂ dx =
      (B dx.2 - dx.1.1 • realHopfScaleDirection u₀ v₀ -
          dx.1.2 • realHopfPhaseDirection u₀ v₀,
        (ψ₁ dx.2, ψ₂ dx.2)) := by
  rfl

/-- Kernel/range simplicity and two separating gauges make the bordered
state derivative invertible. -/
theorem realHopfEigenpairBorderedLinearization_isInvertible
    (B : (E × E) →L[ℝ] (E × E))
    (u₀ v₀ : E) (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (hker : LinearMap.ker B.toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E)))
    (hrange : Disjoint (LinearMap.range B.toLinearMap)
      (Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E))))
    (hcoeff : ∀ a b : ℝ,
      a • realHopfScaleDirection u₀ v₀ +
          b • realHopfPhaseDirection u₀ v₀ = 0 →
        a = 0 ∧ b = 0)
    (hgauge : ∀ x : E × E,
      x ∈ Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E)) →
      ψ₁ x = 0 → ψ₂ x = 0 → x = 0) :
    (realHopfEigenpairBorderedLinearization B u₀ v₀ ψ₁ ψ₂).IsInvertible := by
  let kScale := realHopfScaleDirection u₀ v₀
  let kPhase := realHopfPhaseDirection u₀ v₀
  let L := realHopfEigenpairBorderedLinearization B u₀ v₀ ψ₁ ψ₂
  have hinj : Function.Injective L := by
    intro x y hxy
    suffices x - y = 0 by exact sub_eq_zero.mp this
    let d := x - y
    have hd : L d = 0 := by
      dsimp [d]
      rw [map_sub, hxy, sub_self]
    have hfirst := congrArg Prod.fst hd
    have hgauge₁ := congrArg (fun z => z.2.1) hd
    have hgauge₂ := congrArg (fun z => z.2.2) hd
    change B d.2 - d.1.1 • kScale - d.1.2 • kPhase = 0 at hfirst
    change ψ₁ d.2 = 0 at hgauge₁
    change ψ₂ d.2 = 0 at hgauge₂
    have hspec : B d.2 = d.1.1 • kScale + d.1.2 • kPhase := by
      have h := sub_eq_zero.mp hfirst
      exact eq_add_of_sub_eq' h
    have hcombSpan : d.1.1 • kScale + d.1.2 • kPhase ∈
        Submodule.span ℝ ({kScale, kPhase} : Set (E × E)) := by
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hcombRange : d.1.1 • kScale + d.1.2 • kPhase ∈
        LinearMap.range B.toLinearMap := by
      exact ⟨d.2, hspec⟩
    have hcombZero : d.1.1 • kScale + d.1.2 • kPhase = 0 :=
      (Submodule.disjoint_def.mp hrange)
        _ hcombRange (by simpa only [kScale, kPhase] using hcombSpan)
    obtain ⟨hdsigma, hdomega⟩ := hcoeff d.1.1 d.1.2
      (by simpa only [kScale, kPhase] using hcombZero)
    have hBd : B d.2 = 0 := by rw [hspec, hcombZero]
    have hdSpan : d.2 ∈ Submodule.span ℝ ({kScale, kPhase} : Set (E × E)) := by
      rw [← hker]
      exact hBd
    have hdPair : d.2 = 0 := hgauge d.2
      (by simpa only [kScale, kPhase] using hdSpan) hgauge₁ hgauge₂
    apply Prod.ext
    · exact Prod.ext hdsigma hdomega
    · exact hdPair
  have hdim :
      Module.finrank ℝ (RealHopfEigenpairState E) =
        Module.finrank ℝ (RealHopfEigenpairOutput E) := by
    simp [RealHopfEigenpairState, RealHopfEigenpairOutput, add_comm]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let e : RealHopfEigenpairState E ≃L[ℝ] RealHopfEigenpairOutput E :=
    ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e, rfl⟩

/-- The square bordered equation.  Its first component is the real Hopf
eigenpair equation; its second component fixes scale and phase by requiring
the two gauges to retain their base values. -/
def realHopfEigenpairBorderedEquation
    (A : ℝ → (E →L[ℝ] E))
    (u₀ v₀ : E) (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ) :
    ℝ × RealHopfEigenpairState E → RealHopfEigenpairOutput E :=
  fun qstate =>
    let spectral := qstate.2.1
    let pair := qstate.2.2
    (realHopfPairOperator (A qstate.1) spectral.1 spectral.2 pair,
      (ψ₁ (pair - (u₀, v₀)), ψ₂ (pair - (u₀, v₀))))

@[simp]
theorem realHopfEigenpairBorderedEquation_apply
    (A : ℝ → (E →L[ℝ] E))
    (u₀ v₀ : E) (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (q : ℝ) (state : RealHopfEigenpairState E) :
    realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂ (q, state) =
      (realHopfPairOperator (A q) state.1.1 state.1.2 state.2,
        (ψ₁ (state.2 - (u₀, v₀)),
          ψ₂ (state.2 - (u₀, v₀)))) := by
  rfl

/-- The bordered equation vanishes at its base real Hopf pair. -/
theorem realHopfEigenpairBorderedEquation_base
    (A : ℝ → (E →L[ℝ] E))
    (sigma₀ omega₀ : ℝ) (u₀ v₀ : E)
    (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (hu₀ : A 0 u₀ = sigma₀ • u₀ - omega₀ • v₀)
    (hv₀ : A 0 v₀ = omega₀ • u₀ + sigma₀ • v₀) :
    realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂
      (0, ((sigma₀, omega₀), (u₀, v₀))) = 0 := by
  simp [realHopfEigenpairBorderedEquation, hu₀, hv₀]

/-- `C¹` regularity of the operator family gives `C¹` regularity of the
bordered equation. -/
theorem realHopfEigenpairBorderedEquation_contDiffAt
    (A : ℝ → (E →L[ℝ] E))
    (sigma₀ omega₀ : ℝ) (u₀ v₀ : E)
    (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (hA : ContDiffAt ℝ 1 A 0) :
    ContDiffAt ℝ 1
      (realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂)
      (0, ((sigma₀, omega₀), (u₀, v₀))) := by
  let p₀ : ℝ × RealHopfEigenpairState E :=
    (0, ((sigma₀, omega₀), (u₀, v₀)))
  have hq : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.1) p₀ :=
    contDiffAt_fst
  have hstate : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2) p₀ :=
    contDiffAt_snd
  have hspectral : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2.1) p₀ :=
    contDiffAt_fst.comp p₀ hstate
  have hpair : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2.2) p₀ :=
    contDiffAt_snd.comp p₀ hstate
  have hsigma : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2.1.1) p₀ :=
    contDiffAt_fst.comp p₀ hspectral
  have homega : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2.1.2) p₀ :=
    contDiffAt_snd.comp p₀ hspectral
  have hu : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2.2.1) p₀ :=
    contDiffAt_fst.comp p₀ hpair
  have hv : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => z.2.2.2) p₀ :=
    contDiffAt_snd.comp p₀ hpair
  have hA' : ContDiffAt ℝ 1
      (fun z : ℝ × RealHopfEigenpairState E => A z.1) p₀ :=
    hA.comp p₀ hq
  have hfirst := (hA'.clm_apply hu).sub (hsigma.smul hu) |>.add (homega.smul hv)
  have hsecond := (hA'.clm_apply hv).sub (homega.smul hu) |>.sub (hsigma.smul hv)
  have hpairDelta := hpair.sub (contDiffAt_const (c := (u₀, v₀)))
  have hgauge₁ := ψ₁.contDiff.contDiffAt.comp p₀ hpairDelta
  have hgauge₂ := ψ₂.contDiff.contDiffAt.comp p₀ hpairDelta
  change ContDiffAt ℝ 1
    (fun z : ℝ × RealHopfEigenpairState E =>
      ((A z.1 z.2.2.1 - z.2.1.1 • z.2.2.1 + z.2.1.2 • z.2.2.2,
        A z.1 z.2.2.2 - z.2.1.2 • z.2.2.1 - z.2.1.1 • z.2.2.2),
       (ψ₁ (z.2.2 - (u₀, v₀)), ψ₂ (z.2.2 - (u₀, v₀))))) p₀
  exact (hfirst.prodMk hsecond).prodMk (hgauge₁.prodMk hgauge₂)

/-- The derivative with respect to the implicit state is exactly the
bordered linearization. -/
theorem realHopfEigenpairBorderedEquation_hasFDerivAt_state
    (A : ℝ → (E →L[ℝ] E))
    (sigma₀ omega₀ : ℝ) (u₀ v₀ : E)
    (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ) :
    HasFDerivAt
      (fun state : RealHopfEigenpairState E =>
        realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂ (0, state))
      (realHopfEigenpairBorderedLinearization
        (realHopfPairOperator (A 0) sigma₀ omega₀) u₀ v₀ ψ₁ ψ₂)
      ((sigma₀, omega₀), (u₀, v₀)) := by
  let base : RealHopfEigenpairState E :=
    ((sigma₀, omega₀), (u₀, v₀))
  have hspectral : HasFDerivAt
      (fun state : RealHopfEigenpairState E => state.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E × E)) base :=
    hasFDerivAt_fst
  have hpair : HasFDerivAt
      (fun state : RealHopfEigenpairState E => state.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)) base :=
    hasFDerivAt_snd
  have hsigma : HasFDerivAt
      (fun state : RealHopfEigenpairState E => state.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E × E))) base :=
    hasFDerivAt_fst.comp base hspectral
  have homega : HasFDerivAt
      (fun state : RealHopfEigenpairState E => state.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (E × E))) base :=
    hasFDerivAt_snd.comp base hspectral
  have hu : HasFDerivAt
      (fun state : RealHopfEigenpairState E => state.2.1)
      ((ContinuousLinearMap.fst ℝ E E).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E))) base :=
    hasFDerivAt_fst.comp base hpair
  have hv : HasFDerivAt
      (fun state : RealHopfEigenpairState E => state.2.2)
      ((ContinuousLinearMap.snd ℝ E E).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E))) base :=
    hasFDerivAt_snd.comp base hpair
  have hAu := (A 0).hasFDerivAt.comp base hu
  have hAv := (A 0).hasFDerivAt.comp base hv
  have hfirst := (hAu.sub (hsigma.smul hu)).add (homega.smul hv)
  have hsecond := (hAv.sub (homega.smul hu)).sub (hsigma.smul hv)
  have hpairDelta := hpair.sub_const (u₀, v₀)
  have hgauge₁ := ψ₁.hasFDerivAt.comp base hpairDelta
  have hgauge₂ := ψ₂.hasFDerivAt.comp base hpairDelta
  have htotal := (hfirst.prodMk hsecond).prodMk (hgauge₁.prodMk hgauge₂)
  change HasFDerivAt
    (fun state : RealHopfEigenpairState E =>
      ((A 0 state.2.1 - state.1.1 • state.2.1 + state.1.2 • state.2.2,
        A 0 state.2.2 - state.1.2 • state.2.1 - state.1.1 • state.2.2),
       (ψ₁ (state.2 - (u₀, v₀)), ψ₂ (state.2 - (u₀, v₀)))))
    (realHopfEigenpairBorderedLinearization
      (realHopfPairOperator (A 0) sigma₀ omega₀) u₀ v₀ ψ₁ ψ₂)
    base
  apply htotal.congr_fderiv
  apply ContinuousLinearMap.ext
  intro dx
  simp [realHopfEigenpairBorderedLinearization, realHopfPairOperator,
    realHopfScaleDirection, realHopfPhaseDirection, base]
  constructor <;> module

/-- The state part of the full derivative is the explicit bordered
linearization. -/
theorem realHopfEigenpairBorderedEquation_state_fderiv
    (A : ℝ → (E →L[ℝ] E))
    (sigma₀ omega₀ : ℝ) (u₀ v₀ : E)
    (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (hDiff : DifferentiableAt ℝ
      (realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂)
      (0, ((sigma₀, omega₀), (u₀, v₀)))) :
    fderiv ℝ (realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂)
        (0, ((sigma₀, omega₀), (u₀, v₀))) ∘L
        ContinuousLinearMap.inr ℝ ℝ (RealHopfEigenpairState E) =
      realHopfEigenpairBorderedLinearization
        (realHopfPairOperator (A 0) sigma₀ omega₀) u₀ v₀ ψ₁ ψ₂ := by
  let base : RealHopfEigenpairState E :=
    ((sigma₀, omega₀), (u₀, v₀))
  have hins : HasFDerivAt
      (fun state : RealHopfEigenpairState E => ((0 : ℝ), state))
      (ContinuousLinearMap.inr ℝ ℝ (RealHopfEigenpairState E)) base := by
    exact (hasFDerivAt_const (x := base) (c := (0 : ℝ))).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) base)
  have hchain := hDiff.hasFDerivAt.comp base hins
  exact hchain.unique
    (realHopfEigenpairBorderedEquation_hasFDerivAt_state
      A sigma₀ omega₀ u₀ v₀ ψ₁ ψ₂)

/-- A `C¹` operator family has a local normalized branch of its complete
real Hopf eigendata `(sigma, omega, u, v)`, provided the bordered base
linearization satisfies the stated algebraic simplicity hypotheses. -/
theorem exists_contDiff_local_bordered_realHopfEigenpair_state
    (A : ℝ → (E →L[ℝ] E))
    (sigma₀ omega₀ : ℝ) (u₀ v₀ : E)
    (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (hA : ContDiffAt ℝ 1 A 0)
    (hu₀ : A 0 u₀ = sigma₀ • u₀ - omega₀ • v₀)
    (hv₀ : A 0 v₀ = omega₀ • u₀ + sigma₀ • v₀)
    (hker : LinearMap.ker
        (realHopfPairOperator (A 0) sigma₀ omega₀).toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E)))
    (hrange : Disjoint
      (LinearMap.range
        (realHopfPairOperator (A 0) sigma₀ omega₀).toLinearMap)
      (Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E))))
    (hcoeff : ∀ a b : ℝ,
      a • realHopfScaleDirection u₀ v₀ +
          b • realHopfPhaseDirection u₀ v₀ = 0 →
        a = 0 ∧ b = 0)
    (hgauge : ∀ x : E × E,
      x ∈ Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E)) →
      ψ₁ x = 0 → ψ₂ x = 0 → x = 0) :
    ∃ state : ℝ → RealHopfEigenpairState E,
      state 0 = ((sigma₀, omega₀), (u₀, v₀)) ∧
      ContDiffAt ℝ 1 state 0 ∧
      ∀ᶠ q in nhds 0,
        realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂
          (q, state q) = 0 := by
  let H := realHopfEigenpairBorderedEquation A u₀ v₀ ψ₁ ψ₂
  let base : RealHopfEigenpairState E :=
    ((sigma₀, omega₀), (u₀, v₀))
  have hH : ContDiffAt ℝ 1 H (0, base) := by
    simpa only [H, base] using
      realHopfEigenpairBorderedEquation_contDiffAt
        A sigma₀ omega₀ u₀ v₀ ψ₁ ψ₂ hA
  have hzero : H (0, base) = 0 := by
    simpa only [H, base] using
      realHopfEigenpairBorderedEquation_base
        A sigma₀ omega₀ u₀ v₀ ψ₁ ψ₂ hu₀ hv₀
  have hstateDeriv :
      fderiv ℝ H (0, base) ∘L
          ContinuousLinearMap.inr ℝ ℝ (RealHopfEigenpairState E) =
        realHopfEigenpairBorderedLinearization
          (realHopfPairOperator (A 0) sigma₀ omega₀) u₀ v₀ ψ₁ ψ₂ := by
    simpa only [H, base] using
      realHopfEigenpairBorderedEquation_state_fderiv
        A sigma₀ omega₀ u₀ v₀ ψ₁ ψ₂
        (hH.differentiableAt (by norm_num))
  have hinv :
      (fderiv ℝ H (0, base) ∘L
        ContinuousLinearMap.inr ℝ ℝ (RealHopfEigenpairState E)).IsInvertible := by
    rw [hstateDeriv]
    exact realHopfEigenpairBorderedLinearization_isInvertible
      (realHopfPairOperator (A 0) sigma₀ omega₀) u₀ v₀ ψ₁ ψ₂
      hker hrange hcoeff hgauge
  simpa only [H, base] using
    exists_contDiff_implicit_zero_branch hH (by norm_num) hzero hinv

/-- Componentwise form of the local bordered branch, convenient for
spectral and shooting arguments. -/
theorem exists_contDiff_local_bordered_realHopfEigenpair
    (A : ℝ → (E →L[ℝ] E))
    (sigma₀ omega₀ : ℝ) (u₀ v₀ : E)
    (ψ₁ ψ₂ : (E × E) →L[ℝ] ℝ)
    (hA : ContDiffAt ℝ 1 A 0)
    (hu₀ : A 0 u₀ = sigma₀ • u₀ - omega₀ • v₀)
    (hv₀ : A 0 v₀ = omega₀ • u₀ + sigma₀ • v₀)
    (hker : LinearMap.ker
        (realHopfPairOperator (A 0) sigma₀ omega₀).toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E)))
    (hrange : Disjoint
      (LinearMap.range
        (realHopfPairOperator (A 0) sigma₀ omega₀).toLinearMap)
      (Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E))))
    (hcoeff : ∀ a b : ℝ,
      a • realHopfScaleDirection u₀ v₀ +
          b • realHopfPhaseDirection u₀ v₀ = 0 →
        a = 0 ∧ b = 0)
    (hgauge : ∀ x : E × E,
      x ∈ Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} : Set (E × E)) →
      ψ₁ x = 0 → ψ₂ x = 0 → x = 0) :
    ∃ sigma omega : ℝ → ℝ, ∃ u v : ℝ → E,
      sigma 0 = sigma₀ ∧ omega 0 = omega₀ ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧
      ContDiffAt ℝ 1 sigma 0 ∧ ContDiffAt ℝ 1 omega 0 ∧
      ContDiffAt ℝ 1 u 0 ∧ ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ q in nhds 0,
        (u q ≠ 0 ∨ v q ≠ 0) ∧
        A q (u q) = sigma q • u q - omega q • v q ∧
        A q (v q) = omega q • u q + sigma q • v q ∧
        ψ₁ ((u q, v q) - (u₀, v₀)) = 0 ∧
        ψ₂ ((u q, v q) - (u₀, v₀)) = 0 := by
  obtain ⟨state, hstate₀, hstateDiff, hstateEq⟩ :=
    exists_contDiff_local_bordered_realHopfEigenpair_state
      A sigma₀ omega₀ u₀ v₀ ψ₁ ψ₂ hA hu₀ hv₀
      hker hrange hcoeff hgauge
  let sigma : ℝ → ℝ := fun q => (state q).1.1
  let omega : ℝ → ℝ := fun q => (state q).1.2
  let u : ℝ → E := fun q => (state q).2.1
  let v : ℝ → E := fun q => (state q).2.2
  have hspectral : ContDiffAt ℝ 1 (fun q => (state q).1) 0 :=
    contDiffAt_fst.comp 0 hstateDiff
  have hpair : ContDiffAt ℝ 1 (fun q => (state q).2) 0 :=
    contDiffAt_snd.comp 0 hstateDiff
  have hsigma : ContDiffAt ℝ 1 sigma 0 := by
    exact contDiffAt_fst.comp 0 hspectral
  have homega : ContDiffAt ℝ 1 omega 0 := by
    exact contDiffAt_snd.comp 0 hspectral
  have hu : ContDiffAt ℝ 1 u 0 := by
    exact contDiffAt_fst.comp 0 hpair
  have hv : ContDiffAt ℝ 1 v 0 := by
    exact contDiffAt_snd.comp 0 hpair
  have hscaleNe : realHopfScaleDirection u₀ v₀ ≠ 0 := by
    intro hscale
    have hlinear :
        (1 : ℝ) • realHopfScaleDirection u₀ v₀ +
            (0 : ℝ) • realHopfPhaseDirection u₀ v₀ = 0 := by
      simp only [one_smul, zero_smul, add_zero, hscale]
    have hone := (hcoeff 1 0 hlinear).1
    norm_num at hone
  have hbasePairNe : (u₀, v₀) ≠ (0 : E × E) := by
    simpa only [realHopfScaleDirection] using hscaleNe
  have hstatePairNe : (state 0).2 ≠ (0 : E × E) := by
    rw [hstate₀]
    exact hbasePairNe
  have hpairEventuallyNe : ∀ᶠ q in nhds 0, (state q).2 ≠ (0 : E × E) :=
    hpair.continuousAt.eventually_ne hstatePairNe
  refine ⟨sigma, omega, u, v, ?_, ?_, ?_, ?_,
    hsigma, homega, hu, hv, ?_⟩
  · exact congrArg (fun z => z.1.1) hstate₀
  · exact congrArg (fun z => z.1.2) hstate₀
  · exact congrArg (fun z => z.2.1) hstate₀
  · exact congrArg (fun z => z.2.2) hstate₀
  · filter_upwards [hstateEq, hpairEventuallyNe] with q hq hpairNe
    have hres := congrArg Prod.fst hq
    have hgauges := congrArg Prod.snd hq
    have hres₁ := congrArg Prod.fst hres
    have hres₂ := congrArg Prod.snd hres
    have hgauge₁ := congrArg Prod.fst hgauges
    have hgauge₂ := congrArg Prod.snd hgauges
    change A q (u q) - sigma q • u q + omega q • v q = 0 at hres₁
    change A q (v q) - omega q • u q - sigma q • v q = 0 at hres₂
    change ψ₁ ((u q, v q) - (u₀, v₀)) = 0 at hgauge₁
    change ψ₂ ((u q, v q) - (u₀, v₀)) = 0 at hgauge₂
    have hnonzero : u q ≠ 0 ∨ v q ≠ 0 := by
      by_cases huq : u q = 0
      · right
        intro hvq
        apply hpairNe
        exact Prod.ext huq hvq
      · exact Or.inl huq
    refine ⟨hnonzero, ?_, ?_, hgauge₁, hgauge₂⟩
    · apply eq_sub_of_add_eq
      apply sub_eq_zero.mp
      calc
        A q (u q) + omega q • v q - sigma q • u q =
            A q (u q) - sigma q • u q + omega q • v q := by module
        _ = 0 := hres₁
    · have hleft : A q (v q) - omega q • u q = sigma q • v q :=
        sub_eq_zero.mp hres₂
      have hsum : A q (v q) = sigma q • v q + omega q • u q :=
        sub_eq_iff_eq_add.mp hleft
      simpa only [add_comm] using hsum

end

end ProofProject
