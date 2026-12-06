module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-!
# Global smooth representatives of finite-dimensional germs

Several global APIs (Hadamard division and Picard iteration in particular)
are easiest to use with a globally smooth map, while the analytic data in the
problem are naturally local.  A smooth bump produces a global representative
which agrees with the original map near the base point.
-/

namespace ProofProject

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A globally `C^n` representative of the germ of `f` at `x`. -/
structure ContDiffGermExtension (n : ℕ) (f : E → F) (x : E) where
  extension : E → F
  contDiff_extension : ContDiff ℝ n extension
  eventuallyEq : extension =ᶠ[nhds x] f

/-- Every finite-order smooth germ on a finite-dimensional real normed space
has a globally smooth representative agreeing with it near the base point. -/
theorem exists_contDiffGermExtension {n : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ n f x) :
    Nonempty (ContDiffGermExtension n f x) := by
  have hn : (n : ℕ∞ω) ≠ ∞ := by simp
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hf.eventually hn)
  let bump : ContDiffBump x :=
    ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  let extension : E → F := fun y ↦ bump y • f y
  have hbumpSmooth : ContDiff ℝ n bump := bump.contDiff
  have hextSmooth : ContDiff ℝ n extension := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball x ε
    · exact hbumpSmooth.contDiffAt.smul (hball y hy)
    · have hεle : ε ≤ dist y x := by
        apply le_of_not_gt
        intro hdist
        exact hy (by simpa [mem_ball] using hdist)
      have hrOut : bump.rOut < dist y x := by
        dsimp only [bump]
        linarith
      have hySupport : y ∉ tsupport bump := by
        rw [bump.tsupport_eq]
        simp only [mem_closedBall]
        exact not_le_of_gt hrOut
      have houtside : (tsupport bump)ᶜ ∈ nhds y :=
        isClosed_closure.isOpen_compl.mem_nhds hySupport
      have heq : extension =ᶠ[nhds y] fun _ : E ↦ (0 : F) := by
        filter_upwards [houtside] with z hz
        have hzSupport : z ∉ support bump := by
          intro hzs
          exact hz (subset_tsupport bump hzs)
        have hbzero : bump z = 0 := notMem_support.mp hzSupport
        simp [extension, hbzero]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hextEq : extension =ᶠ[nhds x] f := by
    filter_upwards [bump.eventuallyEq_one] with y hy
    simp [extension, hy]
  exact ⟨⟨extension, hextSmooth, hextEq⟩⟩

end

end ProofProject
