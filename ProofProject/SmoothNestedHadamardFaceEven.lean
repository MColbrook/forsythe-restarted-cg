module

public import ProofProject.SmoothLocalSquareCancellation

@[expose] public section


/-!
# Face and reflection inheritance for nested Hadamard division

This file strengthens the common nested division by transferring two exact
properties of the original germ to its opposite-normal coefficient:

* vanishing on the opposite deleted-support face, and
* evenness in the opposite signed amplitude.

Both transfers use the same local square-cancellation lemma.  The coefficient
constructed by nested division is independent of the primary normal, so it is
enough to establish the properties on the primary-normal zero slice.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {R : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- The common nested division, including inheritance of the deleted-support
face and signed-amplitude reflection properties.  Coordinates are
`(((r,y),s),z)`, with opposite amplitude `y`, opposite normal `s`, and primary
normal `z`. -/
theorem exists_contDiffAt_primary_linear_opposite_sq_decomposition_face_even
    {f : (((R × ℝ) × ℝ) × ℝ) → ℝ} {r₀ : R}
    (hf : ContDiffAt ℝ 4 f (((r₀, 0), 0), 0))
    (hcorner : ∀ᶠ ry in nhds (r₀, 0), f ((ry, 0), 0) = 0)
    (hoppositeLinear : ∀ᶠ ry in nhds (r₀, 0),
      fderiv ℝ (fun p : (R × ℝ) × ℝ ↦ f (p, 0))
        (ry, 0) (0, 1) = 0)
    (hoppositeFace : ∀ᶠ rs in nhds (r₀, 0),
      f (((rs.1, 0), rs.2), 0) = 0)
    (hamplitudeEven :
      (fun p : (R × ℝ) × ℝ ↦
        f (((p.1.1, -p.1.2), p.2), 0)) =ᶠ[nhds ((r₀, 0), 0)]
      (fun p : (R × ℝ) × ℝ ↦
        f (((p.1.1, p.1.2), p.2), 0))) :
    ∃ L C : (((R × ℝ) × ℝ) × ℝ) → ℝ,
      ContDiffAt ℝ 2 L (((r₀, 0), 0), 0) ∧
      ContDiffAt ℝ 2 C (((r₀, 0), 0), 0) ∧
      (∀ᶠ p in nhds (((r₀, 0), 0), 0),
        f p = p.2 * L p + p.1.2 ^ 2 * C p) ∧
      L (((r₀, 0), 0), 0) =
        fderiv ℝ f (((r₀, 0), 0), 0) (0, 1) ∧
      (∀ᶠ p : (((R × ℝ) × ℝ) × ℝ) in nhds (((r₀, 0), 0), 0),
        C (((p.1.1.1, 0), p.1.2), p.2) = 0) ∧
      ((fun p : (((R × ℝ) × ℝ) × ℝ) ↦
          C (((p.1.1.1, -p.1.1.2), p.1.2), p.2)) =ᶠ[
            nhds (((r₀, 0), 0), 0)] C) := by
  let base : (((R × ℝ) × ℝ) × ℝ) := (((r₀, 0), 0), 0)
  obtain ⟨L, C, hL, hC, hdecomp, hLBase, hCPrimary⟩ :=
    exists_contDiffAt_primary_linear_opposite_sq_decomposition
      hf hcorner hoppositeLinear

  let faceInsert : R × ℝ → (((R × ℝ) × ℝ) × ℝ) :=
    fun rs ↦ (((rs.1, 0), rs.2), 0)
  let faceC : R × ℝ → ℝ := fun rs ↦ C (faceInsert rs)
  have hfaceInsert : ContDiff ℝ 2 faceInsert := by
    dsimp [faceInsert]
    fun_prop
  have hfaceInsertBase : faceInsert (r₀, 0) = base := by
    rfl
  have hfaceC : ContDiffAt ℝ 2 faceC (r₀, 0) := by
    have houter : ContDiffAt ℝ 2 C (faceInsert (r₀, 0)) := by
      rw [hfaceInsertBase]
      exact hC
    exact houter.comp (r₀, 0) hfaceInsert.contDiffAt
  have hfaceInsertTendsto :
      Tendsto faceInsert (nhds (r₀, 0)) (nhds base) := by
    rw [← hfaceInsertBase]
    exact hfaceInsert.continuous.continuousAt.tendsto
  have hdecompFace := hfaceInsertTendsto.eventually hdecomp
  have hfaceFactor : ∀ᶠ rs in nhds (r₀, 0),
      rs.2 ^ 2 * faceC rs = 0 := by
    filter_upwards [hoppositeFace, hdecompFace] with rs hq hd
    have hd' : f (faceInsert rs) = rs.2 ^ 2 * C (faceInsert rs) := by
      simpa [faceInsert] using hd
    calc
      rs.2 ^ 2 * faceC rs = f (faceInsert rs) := by
        simpa [faceC] using hd'.symm
      _ = 0 := hq
  have hfaceCZero : ∀ᶠ rs in nhds (r₀, 0), faceC rs = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hfaceC hfaceFactor
  let faceProject : (((R × ℝ) × ℝ) × ℝ) → R × ℝ :=
    fun p ↦ (p.1.1.1, p.1.2)
  have hfaceProject : ContinuousAt faceProject base := by
    dsimp [faceProject]
    fun_prop
  have hfaceProjectBase : faceProject base = (r₀, 0) := by
    rfl
  have hfaceLift := (by
    have ht : Tendsto faceProject (nhds base) (nhds (r₀, 0)) := by
      rw [← hfaceProjectBase]
      exact hfaceProject.tendsto
    exact ht.eventually hfaceCZero)
  have hCOnFace : ∀ᶠ p in nhds base,
      C (((p.1.1.1, 0), p.1.2), p.2) = 0 := by
    filter_upwards [hfaceLift] with p hp
    rw [hCPrimary (((p.1.1.1, 0), p.1.2), p.2)]
    simpa [faceC, faceInsert, faceProject] using hp

  let minusInsert : (R × ℝ) × ℝ → (((R × ℝ) × ℝ) × ℝ) :=
    fun p ↦ (((p.1.1, -p.1.2), p.2), 0)
  let plusInsert : (R × ℝ) × ℝ → (((R × ℝ) × ℝ) × ℝ) :=
    fun p ↦ (((p.1.1, p.1.2), p.2), 0)
  let evenDifference : (R × ℝ) × ℝ → ℝ :=
    fun p ↦ C (minusInsert p) - C (plusInsert p)
  have hminusInsert : ContDiff ℝ 2 minusInsert := by
    dsimp [minusInsert]
    fun_prop
  have hplusInsert : ContDiff ℝ 2 plusInsert := by
    dsimp [plusInsert]
    fun_prop
  have hminusBase : minusInsert ((r₀, 0), 0) = base := by
    simp [minusInsert, base]
  have hplusBase : plusInsert ((r₀, 0), 0) = base := by
    rfl
  have hevenDifference : ContDiffAt ℝ 2 evenDifference ((r₀, 0), 0) := by
    have hm : ContDiffAt ℝ 2 C (minusInsert ((r₀, 0), 0)) := by
      rw [hminusBase]
      exact hC
    have hp : ContDiffAt ℝ 2 C (plusInsert ((r₀, 0), 0)) := by
      rw [hplusBase]
      exact hC
    exact (hm.comp ((r₀, 0), 0) hminusInsert.contDiffAt).sub
      (hp.comp ((r₀, 0), 0) hplusInsert.contDiffAt)
  have hminusTendsto : Tendsto minusInsert
      (nhds ((r₀, 0), 0)) (nhds base) := by
    rw [← hminusBase]
    exact hminusInsert.continuous.continuousAt.tendsto
  have hplusTendsto : Tendsto plusInsert
      (nhds ((r₀, 0), 0)) (nhds base) := by
    rw [← hplusBase]
    exact hplusInsert.continuous.continuousAt.tendsto
  have hdecompMinus := hminusTendsto.eventually hdecomp
  have hdecompPlus := hplusTendsto.eventually hdecomp
  have hevenFactor : ∀ᶠ p in nhds ((r₀, 0), 0),
      p.2 ^ 2 * evenDifference p = 0 := by
    filter_upwards [hamplitudeEven, hdecompMinus, hdecompPlus]
      with p hq hm hp
    have hm' : f (minusInsert p) =
        p.2 ^ 2 * C (minusInsert p) := by
      simpa [minusInsert] using hm
    have hp' : f (plusInsert p) =
        p.2 ^ 2 * C (plusInsert p) := by
      simpa [plusInsert] using hp
    calc
      p.2 ^ 2 * evenDifference p =
          p.2 ^ 2 * C (minusInsert p) -
            p.2 ^ 2 * C (plusInsert p) := by
        simp only [evenDifference]
        ring
      _ = f (minusInsert p) - f (plusInsert p) := by rw [hm', hp']
      _ = 0 := by
        simpa [minusInsert, plusInsert] using sub_eq_zero.mpr hq
  have hevenDifferenceZero : ∀ᶠ p in nhds ((r₀, 0), 0),
      evenDifference p = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hevenDifference hevenFactor
  let dropPrimary : (((R × ℝ) × ℝ) × ℝ) → (R × ℝ) × ℝ :=
    fun p ↦ p.1
  have hdropPrimary : ContinuousAt dropPrimary base := by
    dsimp [dropPrimary]
    fun_prop
  have hdropPrimaryBase : dropPrimary base = ((r₀, 0), 0) := by
    rfl
  have hevenLift := (by
    have ht : Tendsto dropPrimary (nhds base) (nhds ((r₀, 0), 0)) := by
      rw [← hdropPrimaryBase]
      exact hdropPrimary.tendsto
    exact ht.eventually hevenDifferenceZero)
  have hCEven :
      (fun p : (((R × ℝ) × ℝ) × ℝ) ↦
          C (((p.1.1.1, -p.1.1.2), p.1.2), p.2)) =ᶠ[nhds base] C := by
    filter_upwards [hevenLift] with p hp
    rw [hCPrimary (((p.1.1.1, -p.1.1.2), p.1.2), p.2),
      hCPrimary p]
    exact sub_eq_zero.mp (by
      simpa [evenDifference, minusInsert, plusInsert, dropPrimary] using hp)

  exact ⟨L, C, hL, hC, hdecomp, hLBase, hCOnFace, hCEven⟩

end

end ProofProject
