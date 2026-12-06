module

public import ProofProject.SmoothLocalSquareCancellation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-!
# Cancellation of a squared normal along a transverse normal face

In a local chart `((p,s),z)`, continuity cancels `s²` from an identity on
the face `z = 0`: the values with `s ≠ 0` cancel algebraically and the
values with `s = 0` follow by continuity.  This file transports that fact
through a pair-normal submersion chart.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Cancel the square of the penultimate chart coordinate on the zero face
of the last chart coordinate. -/
theorem eventually_eq_zero_on_last_normal_face_of_sq_mul_eq_zero_of_chart
    {chart : E → (P × ℝ) × ℝ} {b : E → ℝ} {x₀ : E}
    {chart' : E ≃L[ℝ] (P × ℝ) × ℝ}
    (hchart : ContDiffAt ℝ 1 chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (P × ℝ) × ℝ) x₀)
    (hbaseS : (chart x₀).1.2 = 0)
    (hbaseZ : (chart x₀).2 = 0)
    (hb : ContDiffAt ℝ 0 b x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      (chart x).2 = 0 → (chart x).1.2 ^ 2 * b x = 0) :
    ∀ᶠ x in nhds x₀, (chart x).2 = 0 → b x = 0 := by
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : (P × ℝ) × ℝ → E :=
    hchart.localInverse hchart' hone
  let p₀ : P := (chart x₀).1.1
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  have hbaseEq : base = chart x₀ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simpa [base, p₀] using hbaseS.symm
    · simpa [base] using hbaseZ.symm
  have hinverseBase : inverse (chart x₀) = x₀ := by
    dsimp only [inverse]
    exact hchart.localInverse_apply_image hchart' hone
  have hinverseSmooth : ContDiffAt ℝ 1 inverse (chart x₀) := by
    dsimp only [inverse]
    exact hchart.to_localInverse hchart' hone
  have hinverseTendsto : Tendsto inverse (nhds (chart x₀)) (nhds x₀) := by
    simpa only [hinverseBase] using hinverseSmooth.continuousAt.tendsto
  have hstrict := hchart.hasStrictFDerivAt' hchart' hone
  have hright : ∀ᶠ q in nhds (chart x₀), chart (inverse q) = q := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_right_inverse
  have hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  let insertZ : P × ℝ → (P × ℝ) × ℝ := fun ps ↦ (ps, 0)
  have hinsertZ : Tendsto insertZ (nhds (p₀, 0)) (nhds (chart x₀)) := by
    have hc : ContinuousAt insertZ (p₀, 0) := by
      dsimp only [insertZ]
      fun_prop
    change Tendsto insertZ (nhds (p₀, 0)) (nhds (insertZ (p₀, 0))) at hc
    rw [show insertZ (p₀, 0) = chart x₀ by
      simpa only [insertZ] using hbaseEq] at hc
    exact hc
  let g : P × ℝ → ℝ := fun ps ↦ b (inverse (ps, 0))
  have hg : ContDiffAt ℝ 0 g (p₀, 0) := by
    have hb' : ContDiffAt ℝ 0 b (inverse (chart x₀)) := by
      simpa only [hinverseBase] using hb
    have hinv0 : ContDiffAt ℝ 0 inverse (chart x₀) :=
      hinverseSmooth.of_le (by norm_num)
    have hcomp : ContDiffAt ℝ 0 (fun q ↦ b (inverse q)) (chart x₀) :=
      hb'.comp (chart x₀) hinv0
    have hinsert0 : ContDiffAt ℝ 0 insertZ (p₀, 0) := by
      dsimp only [insertZ]
      fun_prop
    have hcompBase : ContDiffAt ℝ 0
        (fun q ↦ b (inverse q)) (insertZ (p₀, 0)) := by
      rw [show insertZ (p₀, 0) = chart x₀ by
        simpa only [insertZ] using hbaseEq]
      exact hcomp
    have hcomp' : ContDiffAt ℝ 0
        (fun ps ↦ b (inverse (insertZ ps))) (p₀, 0) :=
      hcompBase.comp (p₀, 0) hinsert0
    simpa only [g, insertZ] using hcomp'
  have hzeroInverse : ∀ᶠ q in nhds (chart x₀),
      (chart (inverse q)).2 = 0 →
        (chart (inverse q)).1.2 ^ 2 * b (inverse q) = 0 :=
    hinverseTendsto hzero
  have hzeroG : ∀ᶠ ps in nhds (p₀, 0), ps.2 ^ 2 * g ps = 0 := by
    have hr := hinsertZ.eventually hright
    have hz := hinsertZ.eventually hzeroInverse
    filter_upwards [hr, hz] with ps hrightPs hzeroPs
    have hlast : (chart (inverse (ps, 0))).2 = 0 := by
      rw [hrightPs]
    have h := hzeroPs hlast
    rw [hrightPs] at h
    simpa only [g] using h
  have hgZero : ∀ᶠ ps in nhds (p₀, 0), g ps = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hg hzeroG
  have hfirstChart : Tendsto (fun x : E ↦ (chart x).1)
      (nhds x₀) (nhds (p₀, 0)) := by
    have hc : ContinuousAt (fun x : E ↦ (chart x).1) x₀ :=
      hchart.continuousAt.fst
    have hvalue : (chart x₀).1 = (p₀, 0) := by
      apply Prod.ext
      · rfl
      · exact hbaseS
    simpa only [hvalue] using hc.tendsto
  have hgChart := hfirstChart.eventually hgZero
  filter_upwards [hgChart, hleft] with x hx hinv hxFace
  change b (inverse ((chart x).1, 0)) = 0 at hx
  have hchartFace : ((chart x).1, (0 : ℝ)) = chart x := by
    apply Prod.ext
    · rfl
    · exact hxFace.symm
  rw [hchartFace, hinv] at hx
  exact hx

/-- Automatic pair-submersion form of square cancellation.  The four
derivative identities normalize the two transverse vectors and construct
the local chart internally. -/
theorem eventually_eq_zero_on_normalZ_face_of_normalS_sq_mul_eq_zero
    {normalS normalZ b : E → ℝ} {x₀ vS vZ : E}
    [FiniteDimensional ℝ E]
    (hnormalS : ContDiffAt ℝ 1 normalS x₀)
    (hnormalZ : ContDiffAt ℝ 1 normalZ x₀)
    (hnormalS0 : normalS x₀ = 0)
    (hnormalZ0 : normalZ x₀ = 0)
    (hSS : fderiv ℝ normalS x₀ vS = 1)
    (hSZ : fderiv ℝ normalS x₀ vZ = 0)
    (hZS : fderiv ℝ normalZ x₀ vS = 0)
    (hZZ : fderiv ℝ normalZ x₀ vZ = 1)
    (hb : ContDiffAt ℝ 0 b x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      normalZ x = 0 → normalS x ^ 2 * b x = 0) :
    ∀ᶠ x in nhds x₀, normalZ x = 0 → b x = 0 := by
  let LS : E →L[ℝ] ℝ := fderiv ℝ normalS x₀
  let LZ : E →L[ℝ] ℝ := fderiv ℝ normalZ x₀
  have hLSvS : LS vS = 1 := by simpa only [LS] using hSS
  have hLSvZ : LS vZ = 0 := by simpa only [LS] using hSZ
  have hLZvS : LZ vS = 0 := by simpa only [LZ] using hZS
  have hLZvZ : LZ vZ = 1 := by simpa only [LZ] using hZZ
  let L : E →L[ℝ] ℝ × ℝ := LS.prod LZ
  let projectionAmbient : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E - LS.smulRight vS - LZ.smulRight vZ
  have hprojectionKernel : ∀ x : E,
      projectionAmbient x ∈ LinearMap.ker L.toLinearMap := by
    intro x
    apply Prod.ext
    · change LS (projectionAmbient x) = 0
      simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_sub, map_smul, hLSvS, hLSvZ, smul_eq_mul, mul_one,
        mul_zero, sub_zero, sub_self]
    · change LZ (projectionAmbient x) = 0
      simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_sub, map_smul, hLZvS, hLZvZ, smul_eq_mul, mul_zero,
        sub_zero, mul_one, sub_self]
  let projection : E →L[ℝ] LinearMap.ker L.toLinearMap :=
    projectionAmbient.codRestrict (LinearMap.ker L.toLinearMap)
      hprojectionKernel
  let split : E →L[ℝ] (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    (projection.prod LS).prod LZ
  have hsplit_injective : Function.Injective split := by
    intro x y hxy
    have hproj : projection x = projection y :=
      congrArg (fun q ↦ q.1.1) hxy
    have hS : LS x = LS y := congrArg (fun q ↦ q.1.2) hxy
    have hZ : LZ x = LZ y := congrArg Prod.snd hxy
    have hambient : projectionAmbient x = projectionAmbient y := by
      exact Subtype.ext_iff.mp hproj
    dsimp only [projectionAmbient] at hambient
    simp only [ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hambient
    rw [hS, hZ] at hambient
    exact sub_left_injective (sub_left_injective hambient)
  have hsplit_surjective : Function.Surjective split := by
    rintro ⟨⟨p, s⟩, z⟩
    refine ⟨(p : E) + s • vS + z • vZ, ?_⟩
    have hpS : LS (p : E) = 0 := by
      have hp := congrArg Prod.fst p.property
      simpa [L] using hp
    have hpZ : LZ (p : E) = 0 := by
      have hp := congrArg Prod.snd p.property
      simpa [L] using hp
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        change projectionAmbient ((p : E) + s • vS + z • vZ) = (p : E)
        simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          hpS, hpZ, hLSvS, hLSvZ, hLZvS, hLZvZ, zero_add,
          smul_eq_mul, mul_one, mul_zero, add_zero]
        module
      · change LS ((p : E) + s • vS + z • vZ) = s
        rw [map_add, map_add, map_smul, map_smul, hpS, hLSvS, hLSvZ]
        simp
    · change LZ ((p : E) + s • vS + z • vZ) = z
      rw [map_add, map_add, map_smul, map_smul, hpZ, hLZvS, hLZvZ]
      simp
  let splitEquiv : E ≃ₗ[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    LinearEquiv.ofBijective split.toLinearMap
      ⟨hsplit_injective, hsplit_surjective⟩
  let splitCLE : E ≃L[ℝ]
      (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    splitEquiv.toContinuousLinearEquiv
  let chart : E → (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    fun x ↦ ((projection (x - x₀), normalS x), normalZ x)
  have hnormalSDeriv : HasFDerivAt normalS LS x₀ := by
    exact hnormalS.differentiableAt (by norm_num) |>.hasFDerivAt
  have hnormalZDeriv : HasFDerivAt normalZ LZ x₀ := by
    exact hnormalZ.differentiableAt (by norm_num) |>.hasFDerivAt
  have hprojectionDeriv :
      HasFDerivAt (fun x : E ↦ projection (x - x₀)) projection x₀ := by
    exact projection.hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).sub_const x₀)
  have hchartDeriv : HasFDerivAt chart split x₀ :=
    (hprojectionDeriv.prodMk hnormalSDeriv).prodMk hnormalZDeriv
  have hsplitCLE :
      (splitCLE : E →L[ℝ]
        (LinearMap.ker L.toLinearMap × ℝ) × ℝ) = split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv' : HasFDerivAt chart
      (splitCLE : E →L[ℝ]
        (LinearMap.ker L.toLinearMap × ℝ) × ℝ) x₀ := by
    simpa only [hsplitCLE] using hchartDeriv
  have hchartSmooth : ContDiffAt ℝ 1 chart x₀ := by
    dsimp only [chart]
    exact (by fun_prop : ContDiffAt ℝ 1
      (fun x : E ↦ projection (x - x₀)) x₀).prodMk hnormalS |>.prodMk hnormalZ
  have hchartS : (chart x₀).1.2 = 0 := by
    simpa only [chart] using hnormalS0
  have hchartZ : (chart x₀).2 = 0 := by
    simpa only [chart] using hnormalZ0
  have hzeroChart : ∀ᶠ x in nhds x₀,
      (chart x).2 = 0 → (chart x).1.2 ^ 2 * b x = 0 := by
    simpa only [chart] using hzero
  simpa only [chart] using
    (eventually_eq_zero_on_last_normal_face_of_sq_mul_eq_zero_of_chart
      hchartSmooth hchartDeriv' hchartS hchartZ hb hzeroChart)

end

end ProofProject
