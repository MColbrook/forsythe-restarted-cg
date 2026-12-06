module

public import ProofProject.FiveNodeCompletionStableFaceShadow
public import ProofProject.ThreeStepCompletionReindexDynamics

@[expose] public section


/-!
# Geometric completion pseudo-orbits in ordered coordinates

When the external neutral set is empty, the mass outside the completion
face has a geometric envelope.  The existing compact regularity bridge and
the pointwise retraction estimate therefore give a geometric, rather than
merely summable, pseudo-orbit defect.  This file transports that estimate
from the ambient spectrum to the ordered completion coordinates.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With no signed-neutral external index, a shifted ordered completion
retraction is a geometrically accurate pseudo-orbit of the exact ordered
restart-three return. -/
theorem ThreeStepCompletionData.neutralFree_ordered_retraction_pseudodefect_geometric
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (hneutral : ¬ (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ (theta D : ℝ) (N : ℕ),
      0 ≤ theta ∧ theta < 1 ∧ 0 ≤ D ∧
        ∀ n,
          dist
              (orderedCompletionRetraction hlam data hcard (N + (n + 1)))
              (threeStepWeightReturn
                (orderedCompletionSpectrum hlam data hcard)
                (orderedCompletionRetraction hlam data hcard (N + n))) ≤
            D * theta ^ n := by
  obtain ⟨theta, C, Ngeo, htheta0, htheta1, hC, hout⟩ :=
    data.neutralFree_outsideMass_geometric
      hblock hnonzero hneutral
  obtain ⟨Nlip, L, hL, htail⟩ :=
    threeStepOrbit_even_face_eventually_uniform_lipschitz
      hblock data.even_outside_summable.tendsto_atTop_zero
  let N := Ngeo + Nlip
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * (N + n)))
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ ι := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * (N + n)))⟩
  have hreturn (n : ℕ) :
      W (n + 1) = threeStepWeightReturn lam (W n) := by
    dsimp only [W]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_weight_return hblock (2 * (N + n))
  have houtShift (n : ℕ) :
      weightOutsideMass data.completion (W n) ≤ C * theta ^ n := by
    have hraw := hout (Nlip + n)
    have hpow : theta ^ (Nlip + n) ≤ theta ^ n := by
      rw [pow_add]
      have hpowN : theta ^ Nlip ≤ 1 :=
        pow_le_one₀ htheta0.le htheta1.le
      have hpowNonneg : 0 ≤ theta ^ n := pow_nonneg htheta0.le n
      nlinarith
    calc
      weightOutsideMass data.completion (W n) =
          weightOutsideMass data.completion
            (spectralWeight (y (2 * (Ngeo + (Nlip + n))))) := by
        simp only [W, N, Nat.add_assoc]
      _ ≤ C * theta ^ (Nlip + n) := hraw
      _ ≤ C * theta ^ n :=
        mul_le_mul_of_nonneg_left hpow hC
  have hhalf (n : ℕ) :
      weightOutsideMass data.completion (W n) ≤ 1 / 2 := by
    have hn := (htail (Ngeo + n)).1
    simpa [W, N, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
  have hLipTail (n : ℕ) :
      dist (threeStepWeightReturn lam (W n))
          (threeStepWeightReturn lam
            (faceRetraction data.completion (W n))) ≤
        L * dist (W n) (faceRetraction data.completion (W n)) := by
    have hn := (htail (Ngeo + n)).2
    simpa [W, N, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hn
  obtain ⟨D, hD, hpseudo⟩ :=
    threeStep_retracted_pseudoorbit_geometric
      hC htheta0.le hL hprob hreturn houtShift hhalf hLipTail
  refine ⟨theta, D, N, htheta0.le, htheta1, hD, fun n ↦ ?_⟩
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let wn := orderedCompletionRetraction hlam data hcard (N + n)
  let wn1 := orderedCompletionRetraction hlam data hcard (N + (n + 1))
  let ret := threeStepWeightReturn
    (orderedCompletionSpectrum hlam data hcard) wn
  have hrestrict := dist_orderedCompletionRestriction_le
    hlam data hcard
    (orderedCompletionExtension hlam data hcard wn1)
    (orderedCompletionExtension hlam data hcard ret)
  have hleft :
      (fun j : Fin m ↦
          orderedCompletionExtension hlam data hcard wn1 (e j)) = wn1 := by
    funext j
    exact orderedCompletionExtension_orderedIndex
      hlam data hcard wn1 j
  have hright :
      (fun j : Fin m ↦
          orderedCompletionExtension hlam data hcard ret (e j)) = ret := by
    funext j
    exact orderedCompletionExtension_orderedIndex
      hlam data hcard ret j
  rw [hleft, hright] at hrestrict
  calc
    dist wn1 ret ≤
        dist (orderedCompletionExtension hlam data hcard wn1)
          (orderedCompletionExtension hlam data hcard ret) := hrestrict
    _ = dist
          (faceRetraction data.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction data.completion (W n))) := by
      rw [orderedCompletionExtension_threeStepWeightReturn,
        orderedCompletionExtension_orderedCompletionRetraction,
        orderedCompletionExtension_orderedCompletionRetraction]
    _ ≤ D * theta ^ n := hpseudo n

end

end ProofProject
