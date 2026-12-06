module

public import ProofProject.SmoothFirstOrderRegularDivision
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-!
# First-order division in a local submersion coordinate

This is the linear-factor companion to `SubmersionSquareDivision`.  It
transports the explicit first-order Hadamard quotient through a local smooth
coordinate chart whose last component is the desired scalar factor.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {E P F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Divide by the last component of a local smooth chart while losing
exactly one derivative. -/
theorem exists_contDiffAt_factor_of_submersion_chart
    {n : ℕ} {chart : E → P × ℝ} {f : E → F} {x₀ : E}
    {chart' : E ≃L[ℝ] P × ℝ}
    (hchart : ContDiffAt ℝ (n + 1) chart x₀)
    (hchart' : HasFDerivAt chart (chart' : E →L[ℝ] P × ℝ) x₀)
    (hbase : (chart x₀).2 = 0)
    (hf : ContDiffAt ℝ (n + 1) f x₀)
    (hzero : ∀ᶠ x in nhds x₀, (chart x).2 = 0 → f x = 0) :
    ∃ q : E → F,
      ContDiffAt ℝ n q x₀ ∧
      ∀ᶠ x in nhds x₀, f x = (chart x).2 • q x := by
  have horder : (n + 1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : P × ℝ → E :=
    hchart.localInverse hchart' horder
  let p₀ : P := (chart x₀).1
  let pulled : P × ℝ → F := fun p ↦ f (inverse p)
  have hbasePair : (p₀, (0 : ℝ)) = chart x₀ := by
    apply Prod.ext
    · rfl
    · simpa [p₀] using hbase.symm
  have hinverseBase : inverse (chart x₀) = x₀ := by
    dsimp only [inverse]
    exact hchart.localInverse_apply_image hchart' horder
  have hinverseSmooth : ContDiffAt ℝ (n + 1) inverse (chart x₀) := by
    dsimp only [inverse]
    exact hchart.to_localInverse hchart' horder
  have hpulledSmooth : ContDiffAt ℝ (n + 1) pulled (p₀, 0) := by
    have hf' : ContDiffAt ℝ (n + 1) f (inverse (chart x₀)) := by
      simpa only [hinverseBase] using hf
    have hcomp : ContDiffAt ℝ (n + 1)
        (fun p ↦ f (inverse p)) (chart x₀) :=
      hf'.comp (chart x₀) hinverseSmooth
    simpa only [pulled, hbasePair] using hcomp
  have hstrict := hchart.hasStrictFDerivAt' hchart' horder
  have hright : ∀ᶠ p in nhds (chart x₀), chart (inverse p) = p := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_right_inverse
  have hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseTendsto : Tendsto inverse (nhds (chart x₀)) (nhds x₀) :=
    by simpa only [hinverseBase] using hinverseSmooth.continuousAt.tendsto
  have hzeroInverse : ∀ᶠ p in nhds (chart x₀),
      (chart (inverse p)).2 = 0 → f (inverse p) = 0 :=
    hinverseTendsto hzero
  let insertZero : P → P × ℝ := fun p ↦ (p, 0)
  have hinsert : Tendsto insertZero (nhds p₀) (nhds (chart x₀)) := by
    have hc : ContinuousAt insertZero p₀ := by
      dsimp only [insertZero]
      fun_prop
    change Tendsto insertZero (nhds p₀) (nhds (insertZero p₀)) at hc
    rw [show insertZero p₀ = chart x₀ by
      simpa only [insertZero] using hbasePair] at hc
    exact hc
  have hface : ∀ᶠ p in nhds p₀, pulled (p, 0) = 0 := by
    have hr := hinsert hright
    have hz := hinsert hzeroInverse
    filter_upwards [hr, hz] with p hp hzp
    have hnormal : (chart (inverse (p, 0))).2 = 0 := by rw [hp]
    exact hzp hnormal
  obtain ⟨coefficient, hcoefficient, hfactor⟩ :=
    exists_contDiffAt_factor_last
      (P := P) (F := F) (n := n) (f := pulled) (p₀ := p₀)
      hpulledSmooth hface
  let q : E → F := fun x ↦ coefficient (chart x)
  have hcoefficient' : ContDiffAt ℝ n coefficient (chart x₀) := by
    simpa only [hbasePair] using hcoefficient
  have hchartN : ContDiffAt ℝ n chart x₀ :=
    hchart.of_le (by norm_num)
  have hq : ContDiffAt ℝ n q x₀ :=
    hcoefficient'.comp x₀ hchartN
  refine ⟨q, hq, ?_⟩
  have hfactor' : ∀ᶠ p in nhds (chart x₀),
      pulled p = p.2 • coefficient p := by
    simpa only [hbasePair] using hfactor
  have hfactorChart : ∀ᶠ x in nhds x₀,
      pulled (chart x) = (chart x).2 • coefficient (chart x) :=
    hchart.continuousAt.tendsto hfactor'
  filter_upwards [hfactorChart, hleft] with x hx hinv
  change f x = (chart x).2 • coefficient (chart x)
  dsimp only [pulled] at hx
  rw [hinv] at hx
  exact hx

/-- A scalar submersion supplies the product chart automatically.  The
chosen vector `v` normalizes its derivative to one. -/
theorem exists_contDiffAt_factor_of_scalar_submersion
    {n : ℕ} {normal : E → ℝ} {f : E → F} {x₀ v : E}
    [FiniteDimensional ℝ E]
    (hnormal : ContDiffAt ℝ (n + 1) normal x₀)
    (hnormal0 : normal x₀ = 0)
    (hv : fderiv ℝ normal x₀ v = 1)
    (hf : ContDiffAt ℝ (n + 1) f x₀)
    (hzero : ∀ᶠ x in nhds x₀, normal x = 0 → f x = 0) :
    ∃ q : E → F,
      ContDiffAt ℝ n q x₀ ∧
      ∀ᶠ x in nhds x₀, f x = normal x • q x := by
  let L : E →L[ℝ] ℝ := fderiv ℝ normal x₀
  have hLv : L v = 1 := by simpa only [L] using hv
  let projectionAmbient : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - L.smulRight v
  have hprojectionKernel : ∀ x : E,
      projectionAmbient x ∈ LinearMap.ker L.toLinearMap := by
    intro x
    change L (projectionAmbient x) = 0
    simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      map_sub, map_smul, hLv, smul_eq_mul, mul_one, sub_self]
  let projection : E →L[ℝ] LinearMap.ker L.toLinearMap :=
    projectionAmbient.codRestrict (LinearMap.ker L.toLinearMap)
      hprojectionKernel
  let split : E →L[ℝ] LinearMap.ker L.toLinearMap × ℝ :=
    projection.prod L
  have hsplit_injective : Function.Injective split := by
    intro x y hxy
    have hproj : projection x = projection y := congrArg Prod.fst hxy
    have hL : L x = L y := congrArg Prod.snd hxy
    have hambient : projectionAmbient x = projectionAmbient y := by
      exact Subtype.ext_iff.mp hproj
    dsimp only [projectionAmbient] at hambient
    simp only [ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hambient
    rw [hL] at hambient
    exact sub_left_injective hambient
  have hsplit_surjective : Function.Surjective split := by
    rintro ⟨p, a⟩
    refine ⟨(p : E) + a • v, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change projectionAmbient ((p : E) + a • v) = (p : E)
      have hp : L (p : E) = 0 := p.property
      simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul, hp, hLv, zero_add, smul_eq_mul, mul_one]
      module
    · change L ((p : E) + a • v) = a
      have hp : L (p : E) = 0 := p.property
      rw [map_add, map_smul, hp, hLv]
      simp
  let splitEquiv : E ≃ₗ[ℝ] LinearMap.ker L.toLinearMap × ℝ :=
    LinearEquiv.ofBijective split.toLinearMap
      ⟨hsplit_injective, hsplit_surjective⟩
  let splitCLE : E ≃L[ℝ] LinearMap.ker L.toLinearMap × ℝ :=
    splitEquiv.toContinuousLinearEquiv
  let chart : E → LinearMap.ker L.toLinearMap × ℝ := fun x ↦
    (projection (x - x₀), normal x)
  have horder : (n + 1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hnormalDeriv : HasFDerivAt normal L x₀ := by
    exact hnormal.differentiableAt horder |>.hasFDerivAt
  have hprojectionDeriv :
      HasFDerivAt (fun x : E ↦ projection (x - x₀)) projection x₀ := by
    exact projection.hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).sub_const x₀)
  have hchartDeriv : HasFDerivAt chart split x₀ :=
    hprojectionDeriv.prodMk hnormalDeriv
  have hsplitCLE :
      (splitCLE : E →L[ℝ] LinearMap.ker L.toLinearMap × ℝ) = split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv' : HasFDerivAt chart
      (splitCLE : E →L[ℝ] LinearMap.ker L.toLinearMap × ℝ) x₀ := by
    simpa only [hsplitCLE] using hchartDeriv
  have hchartSmooth : ContDiffAt ℝ (n + 1) chart x₀ := by
    dsimp only [chart]
    apply ContDiffAt.prodMk
    · fun_prop
    · exact hnormal
  have hchartBase : (chart x₀).2 = 0 := by
    simpa only [chart] using hnormal0
  exact exists_contDiffAt_factor_of_submersion_chart
    hchartSmooth hchartDeriv' hchartBase hf hzero

end

end ProofProject
