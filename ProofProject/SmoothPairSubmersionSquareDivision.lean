module

public import ProofProject.SmoothPairCoordinateSquareDivision
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section


/-!
# Finite-smoothness pair-square division in a local submersion chart

This transports `SmoothPairCoordinateSquareDivision` through a local smooth
coordinate equivalence.  It is the regular-stratum interface which retains
enough derivatives on the three ordinary-square coefficients for subsequent
colon division.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

variable {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Smooth ordinary-square decomposition transported through a chart whose
last two components are the two normal generators. -/
theorem exists_contDiffAt_pair_sq_decomposition_of_submersion_chart
    {n : ℕ} {chart : E → (P × ℝ) × ℝ} {f : E → ℝ} {x₀ : E}
    {chart' : E ≃L[ℝ] (P × ℝ) × ℝ}
    (hchart : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) chart x₀)
    (hchart' : HasFDerivAt chart
      (chart' : E →L[ℝ] (P × ℝ) × ℝ) x₀)
    (hbaseS : (chart x₀).1.2 = 0)
    (hbaseZ : (chart x₀).2 = 0)
    (hf : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) f x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      (chart x).1.2 = 0 → (chart x).2 = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0) :
    ∃ a b c : E → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) a x₀ ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) b x₀ ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) c x₀ ∧
      ∀ᶠ x in nhds x₀,
        f x = (chart x).2 ^ 2 * a x +
          (chart x).2 * (chart x).1.2 * b x +
          (chart x).1.2 ^ 2 * c x := by
  have horder : (↑(n + 2) : WithTop ℕ∞) ≠ 0 := by
    norm_num
  let inverse : (P × ℝ) × ℝ → E :=
    hchart.localInverse hchart' horder
  let p₀ : P := (chart x₀).1.1
  let pulled : (P × ℝ) × ℝ → ℝ := fun p ↦ f (inverse p)
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  have hbaseEq : base = chart x₀ := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simpa [base, p₀] using hbaseS.symm
    · simpa [base] using hbaseZ.symm
  have hinverseBase : inverse (chart x₀) = x₀ := by
    dsimp only [inverse]
    exact hchart.localInverse_apply_image hchart' horder
  have hinverseSmooth :
      ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) inverse (chart x₀) := by
    dsimp only [inverse]
    exact hchart.to_localInverse hchart' horder
  have hpulled :
      ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) pulled base := by
    have hf' : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
        f (inverse (chart x₀)) := by
      simpa only [hinverseBase] using hf
    have hcomp : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
        (fun p ↦ f (inverse p)) (chart x₀) :=
      hf'.comp (chart x₀) hinverseSmooth
    simpa only [pulled, hbaseEq] using hcomp
  have hstrict := hchart.hasStrictFDerivAt' hchart' horder
  have hright : ∀ᶠ p in nhds (chart x₀), chart (inverse p) = p := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_right_inverse
  have hleft : ∀ᶠ x in nhds x₀, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseTendsto : Tendsto inverse (nhds (chart x₀)) (nhds x₀) := by
    simpa only [hinverseBase] using hinverseSmooth.continuousAt.tendsto
  have hzeroInverse : ∀ᶠ p in nhds (chart x₀),
      (chart (inverse p)).1.2 = 0 →
      (chart (inverse p)).2 = 0 →
        f (inverse p) = 0 ∧ fderiv ℝ f (inverse p) = 0 :=
    hinverseTendsto hzero
  have hfTwo : ContDiffAt ℝ 2 f x₀ := hf.of_le (by norm_num)
  have hinverseTwo : ContDiffAt ℝ 2 inverse (chart x₀) :=
    hinverseSmooth.of_le (by norm_num)
  have hfAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 f x :=
    hfTwo.eventually (by simp)
  have hfInverse : ∀ᶠ p in nhds (chart x₀),
      ContDiffAt ℝ 2 f (inverse p) := hinverseTendsto hfAround
  have hinverseAround : ∀ᶠ p in nhds (chart x₀),
      ContDiffAt ℝ 2 inverse p :=
    hinverseTwo.eventually (by simp)
  let corner : P → (P × ℝ) × ℝ := fun p ↦ ((p, 0), 0)
  have hcornerTendsto : Tendsto corner (nhds p₀) (nhds (chart x₀)) := by
    have hc : ContinuousAt corner p₀ := by
      dsimp only [corner]
      fun_prop
    change Tendsto corner (nhds p₀) (nhds (corner p₀)) at hc
    rw [show corner p₀ = chart x₀ by
      simpa only [corner] using hbaseEq] at hc
    exact hc
  have hcornerValue : ∀ᶠ p in nhds p₀, pulled ((p, 0), 0) = 0 := by
    have hr := hcornerTendsto hright
    have hz := hcornerTendsto hzeroInverse
    filter_upwards [hr, hz] with p hp hzp
    have hs : (chart (inverse ((p, 0), 0))).1.2 = 0 := by rw [hp]
    have hz' : (chart (inverse ((p, 0), 0))).2 = 0 := by rw [hp]
    exact (hzp hs hz').1
  have hcornerFDeriv : ∀ᶠ p in nhds p₀,
      fderiv ℝ pulled ((p, 0), 0) = 0 := by
    have hr : ∀ᶠ p in nhds p₀,
        chart (inverse ((p, 0), 0)) = ((p, 0), 0) := by
      simpa only [corner] using hcornerTendsto.eventually hright
    have hz : ∀ᶠ p in nhds p₀,
        (chart (inverse ((p, 0), 0))).1.2 = 0 →
        (chart (inverse ((p, 0), 0))).2 = 0 →
          f (inverse ((p, 0), 0)) = 0 ∧
            fderiv ℝ f (inverse ((p, 0), 0)) = 0 := by
      simpa only [corner] using hcornerTendsto.eventually hzeroInverse
    have hfi : ∀ᶠ p in nhds p₀,
        ContDiffAt ℝ 2 f (inverse ((p, 0), 0)) := by
      simpa only [corner] using hcornerTendsto.eventually hfInverse
    have hini : ∀ᶠ p in nhds p₀,
        ContDiffAt ℝ 2 inverse ((p, 0), 0) := by
      simpa only [corner] using hcornerTendsto.eventually hinverseAround
    filter_upwards [hr, hz, hfi, hini] with p hp hzp hfp hip
    have hs : (chart (inverse ((p, 0), 0))).1.2 = 0 := by rw [hp]
    have hz' : (chart (inverse ((p, 0), 0))).2 = 0 := by rw [hp]
    have hdf : fderiv ℝ f (inverse ((p, 0), 0)) = 0 :=
      (hzp hs hz').2
    have hcomp := fderiv_comp ((p, 0), (0 : ℝ))
      (hfp.differentiableAt (by norm_num))
      (hip.differentiableAt (by norm_num))
    have hfun : pulled = f ∘ inverse := by rfl
    rw [hfun, hcomp, hdf]
    simp
  have hlinearZ : ∀ᶠ p in nhds p₀,
      fderiv ℝ pulled ((p, 0), 0) (0, 1) = 0 := by
    filter_upwards [hcornerFDeriv] with p hp
    rw [hp]
    rfl
  let pulled₀ : P × ℝ → ℝ := fun ps ↦ pulled (ps, 0)
  have hpulledTwo : ContDiffAt ℝ 2 pulled base :=
    hpulled.of_le (by norm_num)
  have hpulledAround : ∀ᶠ z in nhds base, ContDiffAt ℝ 2 pulled z :=
    hpulledTwo.eventually (by simp)
  let insertZ : P × ℝ → (P × ℝ) × ℝ := fun ps ↦ (ps, 0)
  have hinsertZ : Tendsto insertZ (nhds (p₀, 0)) (nhds base) := by
    have hc : ContinuousAt insertZ (p₀, 0) := by
      dsimp only [insertZ]
      fun_prop
    simpa [base, insertZ] using hc.tendsto
  have hlinearS : ∀ᶠ p in nhds p₀,
      fderiv ℝ pulled₀ (p, 0) (0, 1) = 0 := by
    have hcornerInto : Tendsto
        (fun p : P ↦ (p, (0 : ℝ))) (nhds p₀) (nhds (p₀, 0)) := by
      have hc : ContinuousAt (fun p : P ↦ (p, (0 : ℝ))) p₀ := by
        fun_prop
      exact hc.tendsto
    have hsmooth₀ : ∀ᶠ ps in nhds (p₀, 0),
        ContDiffAt ℝ 2 pulled (ps, 0) := by
      simpa only [insertZ] using hinsertZ.eventually hpulledAround
    have hsmooth := hcornerInto.eventually hsmooth₀
    filter_upwards [hcornerFDeriv, hsmooth] with p hdf hsmoothp
    have hinsertDiff : DifferentiableAt ℝ insertZ (p, 0) := by
      dsimp only [insertZ]
      fun_prop
    have hcomp := fderiv_comp (p, (0 : ℝ))
      (hsmoothp.differentiableAt (by norm_num)) hinsertDiff
    have hfun : pulled₀ = pulled ∘ insertZ := by rfl
    rw [hfun, hcomp, hdf]
    simp
  obtain ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hfactor⟩ :=
    exists_contDiffAt_pair_sq_decomposition_last_two
      (n := n) hpulled hcornerValue hlinearS hlinearZ
  let a : E → ℝ := fun x ↦ a₀ (chart x)
  let b : E → ℝ := fun x ↦ b₀ (chart x)
  let c : E → ℝ := fun x ↦ c₀ (chart x)
  have hchartN : ContDiffAt ℝ (↑n : WithTop ℕ∞) chart x₀ :=
    hchart.of_le (by norm_num)
  have ha : ContDiffAt ℝ (↑n : WithTop ℕ∞) a x₀ := by
    have ha₀' : ContDiffAt ℝ (↑n : WithTop ℕ∞) a₀ (chart x₀) := by
      rw [← hbaseEq]
      exact ha₀
    exact ha₀'.comp x₀ hchartN
  have hb : ContDiffAt ℝ (↑n : WithTop ℕ∞) b x₀ := by
    have hb₀' : ContDiffAt ℝ (↑n : WithTop ℕ∞) b₀ (chart x₀) := by
      rw [← hbaseEq]
      exact hb₀
    exact hb₀'.comp x₀ hchartN
  have hc : ContDiffAt ℝ (↑n : WithTop ℕ∞) c x₀ := by
    have hc₀' : ContDiffAt ℝ (↑n : WithTop ℕ∞) c₀ (chart x₀) := by
      rw [← hbaseEq]
      exact hc₀
    exact hc₀'.comp x₀ hchartN
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  have hfactor' : ∀ᶠ p in nhds (chart x₀),
      pulled p = p.2 ^ 2 * a₀ p + p.2 * p.1.2 * b₀ p +
        p.1.2 ^ 2 * c₀ p := by
    rw [← hbaseEq]
    exact hfactor
  have hfactorChart := hchart.continuousAt.tendsto hfactor'
  filter_upwards [hfactorChart, hleft] with x hx hinv
  change f x = (chart x).2 ^ 2 * a₀ (chart x) +
    (chart x).2 * (chart x).1.2 * b₀ (chart x) +
    (chart x).1.2 ^ 2 * c₀ (chart x)
  change f (inverse (chart x)) =
    (chart x).2 ^ 2 * a₀ (chart x) +
      (chart x).2 * (chart x).1.2 * b₀ (chart x) +
      (chart x).1.2 ^ 2 * c₀ (chart x) at hx
  rw [hinv] at hx
  exact hx

/-- Two normalized transverse vectors construct the smooth pair-normal
chart automatically. -/
theorem exists_contDiffAt_pair_sq_decomposition_of_pair_submersion
    {n : ℕ} {normalS normalZ f : E → ℝ} {x₀ vS vZ : E}
    [FiniteDimensional ℝ E]
    (hnormalS : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) normalS x₀)
    (hnormalZ : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) normalZ x₀)
    (hnormalS0 : normalS x₀ = 0)
    (hnormalZ0 : normalZ x₀ = 0)
    (hSS : fderiv ℝ normalS x₀ vS = 1)
    (hSZ : fderiv ℝ normalS x₀ vZ = 0)
    (hZS : fderiv ℝ normalZ x₀ vS = 0)
    (hZZ : fderiv ℝ normalZ x₀ vZ = 1)
    (hf : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) f x₀)
    (hzero : ∀ᶠ x in nhds x₀,
      normalS x = 0 → normalZ x = 0 →
        f x = 0 ∧ fderiv ℝ f x = 0) :
    ∃ a b c : E → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) a x₀ ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) b x₀ ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) c x₀ ∧
      ∀ᶠ x in nhds x₀,
        f x = normalZ x ^ 2 * a x + normalZ x * normalS x * b x +
          normalS x ^ 2 * c x := by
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
  have hchartSmooth :
      ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) chart x₀ := by
    dsimp only [chart]
    exact (by fun_prop : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
      (fun x : E ↦ projection (x - x₀)) x₀).prodMk hnormalS |>.prodMk hnormalZ
  have hchartS : (chart x₀).1.2 = 0 := by
    simpa only [chart] using hnormalS0
  have hchartZ : (chart x₀).2 = 0 := by
    simpa only [chart] using hnormalZ0
  simpa only [chart] using
    (exists_contDiffAt_pair_sq_decomposition_of_submersion_chart
      (n := n) hchartSmooth hchartDeriv' hchartS hchartZ hf hzero)

end

end ProofProject
