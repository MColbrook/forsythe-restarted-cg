module

public import ProofProject.SmoothPairSubmersionSquareDivision

@[expose] public section


/-!
# Punctured continuation for one signed amplitude

On the common zero set of a pair submersion, a single nontrivial linear
amplitude cuts out a hyperplane.  Consequently a continuous value-and-first-
jet identity known off that hyperplane extends across it.  This is the
one-face counterpart of `PairSubmersionPuncturedJet`, where two endpoint
amplitudes have to be removed simultaneously.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 5000000

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A punctured value-and-first-jet identity extends across one linear
amplitude hyperplane on the common zero set of a pair submersion.

The vector `eA` need not itself be tangent to the common zero set.  The
submersion projection replaces it by a tangent vector without changing its
amplitude because the amplitude vanishes on the two normalized normal
directions. -/
theorem eventually_corner_jet_of_pair_submersion_punctured_linear_amplitude
    {normalS normalZ f : E → ℝ} {vS vZ eA : E}
    (amp : E →L[ℝ] ℝ)
    (hnormalS : ContDiffAt ℝ 2 normalS 0)
    (hnormalZ : ContDiffAt ℝ 2 normalZ 0)
    (hnormalS0 : normalS 0 = 0)
    (hnormalZ0 : normalZ 0 = 0)
    (hSS : fderiv ℝ normalS 0 vS = 1)
    (hSZ : fderiv ℝ normalS 0 vZ = 0)
    (hZS : fderiv ℝ normalZ 0 vS = 0)
    (hZZ : fderiv ℝ normalZ 0 vZ = 1)
    (hampvS : amp vS = 0) (hampvZ : amp vZ = 0)
    (hampeA : amp eA = 1)
    (hf : ContDiffAt ℝ 2 f 0)
    (hpunctured : ∀ᶠ x in nhds 0,
      normalS x = 0 → normalZ x = 0 → amp x ≠ 0 →
        f x = 0 ∧ fderiv ℝ f x = 0) :
    ∀ᶠ x in nhds 0, normalS x = 0 → normalZ x = 0 →
      f x = 0 ∧ fderiv ℝ f x = 0 := by
  let LS : E →L[ℝ] ℝ := fderiv ℝ normalS 0
  let LZ : E →L[ℝ] ℝ := fderiv ℝ normalZ 0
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
  have hampProjection (x : E) : amp (projection x : E) = amp x := by
    change amp (projectionAmbient x) = amp x
    simp only [projectionAmbient, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      map_sub, map_smul, hampvS, hampvZ, smul_eq_mul, mul_zero,
      sub_zero]
  let eASub : LinearMap.ker L.toLinearMap := projection eA
  have hampeASub : amp (eASub : E) = 1 := by
    rw [show amp (eASub : E) = amp eA by
      simpa only [eASub] using hampProjection eA]
    exact hampeA
  let split : E →L[ℝ] (LinearMap.ker L.toLinearMap × ℝ) × ℝ :=
    (projection.prod LS).prod LZ
  have hsplit_injective : Function.Injective split := by
    intro x y hxy
    have hproj : projection x = projection y :=
      congrArg (fun q ↦ q.1.1) hxy
    have hS : LS x = LS y := congrArg (fun q ↦ q.1.2) hxy
    have hZ : LZ x = LZ y := congrArg Prod.snd hxy
    have hambient : projectionAmbient x = projectionAmbient y :=
      Subtype.ext_iff.mp hproj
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
  let Coord := (LinearMap.ker L.toLinearMap × ℝ) × ℝ
  let chart : E → Coord := fun x ↦
    ((projection x, normalS x), normalZ x)
  have hnormalSDeriv : HasFDerivAt normalS LS 0 :=
    (hnormalS.differentiableAt (by norm_num)).hasFDerivAt
  have hnormalZDeriv : HasFDerivAt normalZ LZ 0 :=
    (hnormalZ.differentiableAt (by norm_num)).hasFDerivAt
  have hchartDeriv : HasFDerivAt chart split 0 := by
    exact (projection.hasFDerivAt.prodMk hnormalSDeriv).prodMk hnormalZDeriv
  have hsplitCLE : (splitCLE : E →L[ℝ] Coord) = split := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hchartDeriv' : HasFDerivAt chart
      (splitCLE : E →L[ℝ] Coord) 0 := by
    simpa only [hsplitCLE] using hchartDeriv
  have hchartSmooth : ContDiffAt ℝ 2 chart 0 := by
    dsimp only [chart]
    exact projection.contDiff.contDiffAt.prodMk hnormalS |>.prodMk hnormalZ
  have hchartZero : chart 0 = 0 := by
    apply Prod.ext
    · apply Prod.ext
      · exact map_zero projection
      · exact hnormalS0
    · exact hnormalZ0
  have height : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : Coord → E :=
    hchartSmooth.localInverse hchartDeriv' height
  have hinverseZero : inverse 0 = 0 := by
    have h := hchartSmooth.localInverse_apply_image hchartDeriv' height
    rw [hchartZero] at h
    exact h
  have hinverseSmooth : ContDiffAt ℝ 2 inverse 0 := by
    have h := hchartSmooth.to_localInverse hchartDeriv' height
    rw [hchartZero] at h
    exact h
  have hstrict := hchartSmooth.hasStrictFDerivAt' hchartDeriv' height
  have hright : ∀ᶠ q in nhds 0, chart (inverse q) = q := by
    have h := hstrict.eventually_right_inverse
    rw [hchartZero] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x in nhds 0, inverse (chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseT : Tendsto inverse (nhds 0) (nhds 0) := by
    simpa only [hinverseZero] using hinverseSmooth.continuousAt.tendsto
  have hpuncturedInv := hinverseT.eventually hpunctured
  have hfAround : ∀ᶠ x in nhds 0, ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  have hfInv := hinverseT.eventually hfAround
  have hinverseAround : ∀ᶠ q in nhds 0, ContDiffAt ℝ 1 inverse q :=
    (hinverseSmooth.of_le (by norm_num)).eventually (by simp)
  let G : Coord → ℝ × (E →L[ℝ] ℝ) := fun q ↦
    (f (inverse q), fderiv ℝ f (inverse q))
  have hGContinuous : ∀ᶠ q in nhds 0, ContinuousAt G q := by
    filter_upwards [hfInv, hinverseAround] with q hfq hiq
    have hval : ContinuousAt (fun r : Coord ↦ f (inverse r)) q :=
      hfq.continuousAt.comp hiq.continuousAt
    have hjet : ContinuousAt
        (fun r : Coord ↦ fderiv ℝ f (inverse r)) q :=
      (hfq.continuousAt_fderiv (by norm_num)).comp hiq.continuousAt
    exact hval.prodMk hjet
  have hall : ∀ᶠ q in nhds 0,
      chart (inverse q) = q ∧
      (normalS (inverse q) = 0 → normalZ (inverse q) = 0 →
        amp (inverse q) ≠ 0 →
          f (inverse q) = 0 ∧ fderiv ℝ f (inverse q) = 0) ∧
      ContinuousAt G q := by
    filter_upwards [hright, hpuncturedInv, hGContinuous] with q hr hp hc
    exact ⟨hr, hp, hc⟩
  rcases mem_nhds_iff.1 hall with ⟨U, hUsub, hUopen, hzeroU⟩
  have hchartT : Tendsto chart (nhds 0) (nhds 0) := by
    simpa only [hchartZero] using hchartSmooth.continuousAt.tendsto
  have hchartU : ∀ᶠ x in nhds 0, chart x ∈ U :=
    hchartT.eventually (hUopen.mem_nhds hzeroU)
  filter_upwards [hleft, hchartU] with x hix hxU
  intro hsx hzx
  let k : LinearMap.ker L.toLinearMap := (chart x).1.1
  let slice : ℝ → Coord := fun a ↦
    ((k + a • eASub, 0), 0)
  have hsliceContinuous : Continuous slice := by
    dsimp only [slice]
    fun_prop
  have hsliceZero : slice 0 = chart x := by
    apply Prod.ext
    · apply Prod.ext
      · simp [slice, k]
      · simpa [slice, chart] using hsx.symm
    · simpa [slice, chart] using hzx.symm
  let V : Set ℝ := slice ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage hsliceContinuous
  have hzeroV : (0 : ℝ) ∈ V := by
    change slice 0 ∈ U
    rw [hsliceZero]
    exact hxU
  have hGVContinuous : ContinuousOn (fun a ↦ G (slice a)) V := by
    intro a ha
    exact (hUsub ha).2.2.comp hsliceContinuous.continuousAt
      |>.continuousWithinAt
  let D : Set ℝ := {-(amp (k : E))}ᶜ
  have hD : Dense D := dense_compl_singleton (-(amp (k : E)))
  have hGZeroDense : Set.EqOn (fun a ↦ G (slice a))
      (fun _ ↦ (0 : ℝ × (E →L[ℝ] ℝ))) (V ∩ D) := by
    intro a ha
    obtain ⟨hr, hp, -⟩ := hUsub ha.1
    have hsInv : normalS (inverse (slice a)) = 0 := by
      have h := congrArg (fun q : Coord ↦ q.1.2) hr
      simpa only [slice, chart] using h
    have hzInv : normalZ (inverse (slice a)) = 0 := by
      have h := congrArg (fun q : Coord ↦ q.2) hr
      simpa only [slice, chart] using h
    have hproj : projection (inverse (slice a)) = k + a • eASub :=
      congrArg (fun q : Coord ↦ q.1.1) hr
    have hprojCoe : (projection (inverse (slice a)) : E) =
        (k : E) + a • (eASub : E) := congrArg Subtype.val hproj
    have hampInv : amp (inverse (slice a)) = amp (k : E) + a := by
      calc
        amp (inverse (slice a)) =
            amp (projection (inverse (slice a)) : E) :=
          (hampProjection _).symm
        _ = amp ((k : E) + a • (eASub : E)) := by rw [hprojCoe]
        _ = amp (k : E) + a := by simp [hampeASub]
    have hacoord : a ≠ -(amp (k : E)) := by
      simpa [D] using ha.2
    have hampne : amp (inverse (slice a)) ≠ 0 := by
      rw [hampInv]
      intro hzero
      apply hacoord
      linarith
    have hj := hp hsInv hzInv hampne
    change (f (inverse (slice a)), fderiv ℝ f (inverse (slice a))) = 0
    exact Prod.ext hj.1 hj.2
  have hGZero : Set.EqOn (fun a ↦ G (slice a))
      (fun _ ↦ (0 : ℝ × (E →L[ℝ] ℝ))) V :=
    hGZeroDense.of_subset_closure hGVContinuous continuousOn_const
      inter_subset_left (hD.open_subset_closure_inter hVopen)
  have hzeroPair := hGZero hzeroV
  have hGchart : G (chart x) = 0 := by
    rw [← hsliceZero]
    exact hzeroPair
  have hval := congrArg Prod.fst hGchart
  have hjet := congrArg Prod.snd hGchart
  constructor
  · simpa [G, hix] using hval
  · simpa [G, hix] using hjet

end

end ProofProject
