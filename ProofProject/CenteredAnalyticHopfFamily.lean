module

public import ProofProject.RestartFourAnalyticHopfFamilySeed
public import ProofProject.ContDiffGermExtension

@[expose] public section


/-!
# Centering an analytic Hopf family

The shooting reduction is most transparent after translating both the
selected parameter and the analytic equilibrium curve to zero.  This module
performs that translation once and retains the exact certified state
derivative.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Translate an analytic Hopf family so that its selected parameter and
equilibrium are both the origin. -/
def centeredAnalyticHopfField {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n)
    (mux : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  seed.field
    (seed.parameter + mux.1,
      seed.equilibrium (seed.parameter + mux.1) + mux.2)

/-- Centering preserves joint analyticity at the selected point. -/
theorem centeredAnalyticHopfField_analyticAt {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    AnalyticAt ℝ (centeredAnalyticHopfField seed)
      ((0 : ℝ), (0 : Fin n → ℝ)) := by
  have hmu : AnalyticAt ℝ
      (fun mux : ℝ × (Fin n → ℝ) ↦ seed.parameter + mux.1)
      ((0 : ℝ), (0 : Fin n → ℝ)) :=
    analyticAt_const.add analyticAt_fst
  have heq : AnalyticAt ℝ
      (fun mux : ℝ × (Fin n → ℝ) ↦
        seed.equilibrium (seed.parameter + mux.1))
      ((0 : ℝ), (0 : Fin n → ℝ)) := by
    have houter : AnalyticAt ℝ seed.equilibrium
        (seed.parameter + (((0 : ℝ), (0 : Fin n → ℝ))).1) := by
      simpa using seed.equilibrium_analyticAt
    change AnalyticAt ℝ
      (seed.equilibrium ∘
        fun mux : ℝ × (Fin n → ℝ) ↦ seed.parameter + mux.1)
      ((0 : ℝ), (0 : Fin n → ℝ))
    exact houter.comp
      (f := fun mux : ℝ × (Fin n → ℝ) ↦ seed.parameter + mux.1) hmu
  have hx : AnalyticAt ℝ
      (fun mux : ℝ × (Fin n → ℝ) ↦
        seed.equilibrium (seed.parameter + mux.1) + mux.2)
      ((0 : ℝ), (0 : Fin n → ℝ)) :=
    heq.add analyticAt_snd
  have harg : AnalyticAt ℝ
      (fun mux : ℝ × (Fin n → ℝ) ↦
        (seed.parameter + mux.1,
          seed.equilibrium (seed.parameter + mux.1) + mux.2))
      ((0 : ℝ), (0 : Fin n → ℝ)) :=
    hmu.prod hx
  have houter : AnalyticAt ℝ seed.field
      (seed.parameter + (((0 : ℝ), (0 : Fin n → ℝ))).1,
        seed.equilibrium
            (seed.parameter + (((0 : ℝ), (0 : Fin n → ℝ))).1) +
          (((0 : ℝ), (0 : Fin n → ℝ))).2) := by
    simpa using seed.field_analyticAt
  change AnalyticAt ℝ
    (seed.field ∘
      fun mux : ℝ × (Fin n → ℝ) ↦
        (seed.parameter + mux.1,
          seed.equilibrium (seed.parameter + mux.1) + mux.2))
    ((0 : ℝ), (0 : Fin n → ℝ))
  exact houter.comp
    (f := fun mux : ℝ × (Fin n → ℝ) ↦
      (seed.parameter + mux.1,
        seed.equilibrium (seed.parameter + mux.1) + mux.2)) harg

/-- The centered family vanishes on the zero-state face for every parameter
in a neighbourhood of the origin. -/
theorem centeredAnalyticHopfField_eventually_zero {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    ∀ᶠ mu in nhds (0 : ℝ),
      centeredAnalyticHopfField seed (mu, 0) = 0 := by
  have htend : Tendsto (fun mu : ℝ ↦ seed.parameter + mu)
      (nhds 0) (nhds seed.parameter) := by
    have hc : Tendsto (fun _ : ℝ ↦ seed.parameter)
        (nhds 0) (nhds seed.parameter) := tendsto_const_nhds
    have hi : Tendsto (fun mu : ℝ ↦ mu) (nhds 0) (nhds 0) :=
      tendsto_id
    simpa using hc.add hi
  filter_upwards [htend.eventually seed.equilibrium_zero] with mu hmu
  simpa [centeredAnalyticHopfField] using hmu

/-- The state derivative of the centered family at the origin is exactly the
certified Hopf linearisation. -/
theorem centeredAnalyticHopfField_hasFDerivAt_state {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    HasFDerivAt (fun x : Fin n → ℝ ↦
      centeredAnalyticHopfField seed (0, x))
      ((seed.linearData.linearization).toLin').toContinuousLinearMap 0 := by
  have htranslate : HasFDerivAt
      (fun x : Fin n → ℝ ↦ seed.equilibrium seed.parameter + x)
      (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    exact (hasFDerivAt_id (𝕜 := ℝ)
      (0 : Fin n → ℝ)).const_add (seed.equilibrium seed.parameter)
  have houter : HasFDerivAt
      (fun z ↦ seed.field (seed.parameter, z))
      ((seed.linearData.linearization).toLin').toContinuousLinearMap
      (seed.equilibrium seed.parameter + (0 : Fin n → ℝ)) := by
    simpa using seed.hasFDerivAt_state
  have hcomp := houter.comp (x := (0 : Fin n → ℝ)) htranslate
  have hderiv :
      ((seed.linearData.linearization).toLin').toContinuousLinearMap.comp
          (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
        ((seed.linearData.linearization).toLin').toContinuousLinearMap := by
    exact ContinuousLinearMap.comp_id _
  have hcomp' := hcomp.congr_fderiv hderiv
  simpa [centeredAnalyticHopfField] using hcomp'

/-- A chosen global `C⁴` representative of the centered analytic germ. -/
def centeredAnalyticHopfGermExtension {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    ContDiffGermExtension 4 (centeredAnalyticHopfField seed)
      ((0 : ℝ), (0 : Fin n → ℝ)) :=
  Classical.choice <| exists_contDiffGermExtension
    (centeredAnalyticHopfField_analyticAt seed).contDiffAt

/-- Globalize the centered germ and subtract its zero-state face.  This
retains the original germ while making `x = 0` an equilibrium for every real
parameter, which is exactly the global face identity used by amplitude
division. -/
def globalCenteredAnalyticHopfField {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n)
    (mux : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  let ext := (centeredAnalyticHopfGermExtension seed).extension
  ext mux - ext (mux.1, 0)

/-- The global centered representative is `C⁴`. -/
theorem globalCenteredAnalyticHopfField_contDiff {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    ContDiff ℝ 4 (globalCenteredAnalyticHopfField seed) := by
  let data := centeredAnalyticHopfGermExtension seed
  have hext : ContDiff ℝ 4 data.extension := data.contDiff_extension
  have hfaceArg : ContDiff ℝ 4
      (fun mux : ℝ × (Fin n → ℝ) ↦ (mux.1, (0 : Fin n → ℝ))) := by
    fun_prop
  have hface : ContDiff ℝ 4
      (fun mux : ℝ × (Fin n → ℝ) ↦ data.extension (mux.1, 0)) := by
    exact hext.comp hfaceArg
  change ContDiff ℝ 4
    (fun mux : ℝ × (Fin n → ℝ) ↦
      data.extension mux - data.extension (mux.1, 0))
  exact hext.sub hface

/-- The global representative has the equilibrium face identically, not
merely locally. -/
@[simp] theorem globalCenteredAnalyticHopfField_zero {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) (mu : ℝ) :
    globalCenteredAnalyticHopfField seed (mu, 0) = 0 := by
  simp [globalCenteredAnalyticHopfField]

/-- The global representative agrees with the actual centered leading family
on a neighbourhood of the Hopf point. -/
theorem globalCenteredAnalyticHopfField_eventuallyEq {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    globalCenteredAnalyticHopfField seed =ᶠ[
      nhds ((0 : ℝ), (0 : Fin n → ℝ))]
      centeredAnalyticHopfField seed := by
  let data := centeredAnalyticHopfGermExtension seed
  have hext := data.eventuallyEq
  have hzeroArg : Tendsto
      (fun mux : ℝ × (Fin n → ℝ) ↦ (mux.1, (0 : Fin n → ℝ)))
      (nhds ((0 : ℝ), (0 : Fin n → ℝ)))
      (nhds ((0 : ℝ), (0 : Fin n → ℝ))) := by
    exact (continuousAt_fst.prodMk continuousAt_const).tendsto
  have hextZero := hzeroArg.eventually hext
  have hfst : Tendsto (fun mux : ℝ × (Fin n → ℝ) ↦ mux.1)
      (nhds ((0 : ℝ), (0 : Fin n → ℝ))) (nhds 0) := by
    exact continuousAt_fst.tendsto
  have hface := hfst.eventually
    (centeredAnalyticHopfField_eventually_zero seed)
  filter_upwards [hext, hextZero, hface] with mux hmux hzero hfaceZero
  simp only [globalCenteredAnalyticHopfField]
  rw [hmux, hzero, hfaceZero, sub_zero]

/-- Globalization does not change the certified state derivative at the
origin. -/
theorem globalCenteredAnalyticHopfField_hasFDerivAt_state {n : ℕ}
    (seed : AnalyticVisibleHopfFamilySeed n) :
    HasFDerivAt (fun x : Fin n → ℝ ↦
      globalCenteredAnalyticHopfField seed (0, x))
      ((seed.linearData.linearization).toLin').toContinuousLinearMap 0 := by
  have hslice :
      (fun x : Fin n → ℝ ↦ globalCenteredAnalyticHopfField seed (0, x)) =ᶠ[
        nhds 0]
        (fun x : Fin n → ℝ ↦ centeredAnalyticHopfField seed (0, x)) := by
    have hins : Tendsto (fun x : Fin n → ℝ ↦ ((0 : ℝ), x))
        (nhds 0) (nhds ((0 : ℝ), (0 : Fin n → ℝ))) := by
      exact (continuousAt_const.prodMk continuousAt_id).tendsto
    exact hins.eventually
      (globalCenteredAnalyticHopfField_eventuallyEq seed)
  exact (centeredAnalyticHopfField_hasFDerivAt_state seed).congr_of_eventuallyEq
    hslice

end

end ProofProject
