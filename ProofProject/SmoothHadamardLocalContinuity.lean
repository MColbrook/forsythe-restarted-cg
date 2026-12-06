module

public import ProofProject.SmoothHadamardDivision

@[expose] public section


/-!
# Locally continuous representatives for Hadamard division

`ContinuousAt` at one centre is not enough to glue coefficient functions on
an open cover.  A finite-order smooth germ nevertheless admits a Hadamard
coefficient which is continuous on a whole neighbourhood: replace the germ
by a global smooth representative and use the explicit integral
coefficient.  This module exposes that slightly stronger conclusion.
-/

namespace ProofProject

noncomputable section

open Filter

variable {P F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A `C²` even germ which vanishes on its nearby zero section has an exact
square factor that is globally continuous.  Only the factor identity is
local; this is exactly the regularity needed before shrinking to an open
colon chart. -/
theorem exists_continuous_sq_factor_last_of_even_face
    {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ 2 f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (heven : (fun p : P × ℝ ↦ f (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] f) :
    ∃ q : P × ℝ → F, Continuous q ∧
      ∀ᶠ p in nhds (p₀, 0), f p = p.2 ^ 2 • q p := by
  obtain ⟨g, hg, hgf⟩ :=
    ProofProject.ContDiffAt.exists_contDiff_eventuallyEq hf
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : Continuous reflect := by
    dsimp [reflect]
    fun_prop
  have hreflect₀ : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hc : ContinuousAt reflect (p₀, 0) := hreflect.continuousAt
    simpa only [hreflect₀] using hc.tendsto
  have hgfReflect := hreflectT.eventually hgf
  have hgeven :
      (fun p : P × ℝ ↦ g (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] g := by
    filter_upwards [hgfReflect, heven, hgf] with p hgr hfe hgp
    change g (reflect p) = g p
    rw [hgr, hgp]
    exact hfe
  let insertZero : P → P × ℝ := fun p ↦ (p, 0)
  have hinsert : Tendsto insertZero (nhds p₀) (nhds (p₀, 0)) := by
    have hc : Continuous insertZero := by
      dsimp [insertZero]
      fun_prop
    exact hc.continuousAt.tendsto
  have hgfFace := hinsert.eventually hgf
  have hgface : ∀ᶠ p in nhds p₀, g (p, 0) = 0 := by
    filter_upwards [hgfFace, hface] with p hgp hfp
    exact hgp.trans hfp
  have hglinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ g (p, 0) (0, 1) = 0 :=
    eventually_fderiv_last_eq_zero_of_eventually_even
      (hg.contDiffAt.of_le (by norm_num)) hgeven
  let q : P × ℝ → F := fun p ↦
    secondOrderHadamardCoefficient g (p.1, 0) (0, 1) p.2
  have hq : Continuous q := by
    have hcoeff := continuous_secondOrderHadamardCoefficient hg (0, 1)
    have hembed : Continuous
        (fun p : P × ℝ ↦ ((p.1, (0 : ℝ)), p.2)) := by
      fun_prop
    simpa only [q, Function.comp_def] using hcoeff.comp hembed
  have hfst : Tendsto (fun p : P × ℝ ↦ p.1)
      (nhds (p₀, 0)) (nhds p₀) := continuous_fst.continuousAt.tendsto
  have hgface' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      g (p.1, 0) = 0 := hfst.eventually hgface
  have hglinear' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      fderiv ℝ g (p.1, 0) (0, 1) = 0 := hfst.eventually hglinear
  refine ⟨q, hq, ?_⟩
  filter_upwards [hgf, hgface', hglinear'] with p hgp hpFace hpLinear
  have hTaylor := map_add_smul_eq_sq_smul_secondOrderHadamard
    (f := g) (x := (p.1, 0)) (e := (0, 1)) (a := p.2)
    (fun _ _ ↦ hg.contDiffAt) hpFace hpLinear
  rw [← hgp]
  simpa [q, smul_eq_mul] using hTaylor

end

end ProofProject
