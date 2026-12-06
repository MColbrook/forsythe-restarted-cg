module

public import ProofProject.SmoothHadamardDivision
public import ProofProject.SmoothParametricIntervalIntegral

@[expose] public section


/-!
# Finite smoothness of the parameterized Hadamard quotient

The explicit second-order Hadamard coefficient uses an interval integral of
the second derivative.  Fixed-interval parametric integration therefore
shows that it loses exactly two derivatives and no more.  This is the
regularity upgrade needed before taking the two-normal collision jet.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Interval

set_option maxHeartbeats 2400000

variable {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Globally, the parameterized second-order Hadamard coefficient of a
`C^(n+2)` function is `C^n`. -/
theorem contDiff_parameterizedSecondOrderHadamardCoefficient
    {n : ℕ} {f : P × ℝ → F}
    (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (parameterizedSecondOrderHadamardCoefficient f) := by
  let e : P × ℝ := (0, 1)
  let G : (P × ℝ) → ℝ → F := fun p t ↦
    (1 - t) • iteratedFDeriv ℝ 2 f
      ((p.1, 0) + t • (p.2 • e)) (fun _ ↦ e)
  have hd2 : ContDiff ℝ n (iteratedFDeriv ℝ 2 f) := by
    apply hf.iteratedFDeriv_right
    norm_num
  let line : ((P × ℝ) × ℝ) → P × ℝ := fun q ↦
    (q.1.1, 0) + q.2 • (q.1.2 • e)
  have hline : ContDiff ℝ n line := by
    dsimp [line, e]
    fun_prop
  have hd2line : ContDiff ℝ n
      (fun q ↦ iteratedFDeriv ℝ 2 f (line q)) := by
    simpa only [Function.comp_def] using hd2.comp hline
  let evalDir : ((P × ℝ)[×2]→L[ℝ] F) →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ P × ℝ) F
      (fun _ ↦ e)
  have heval : ContDiff ℝ n
      (fun q ↦ iteratedFDeriv ℝ 2 f (line q) (fun _ ↦ e)) := by
    have hraw := evalDir.contDiff.comp hd2line
    simpa only [Function.comp_def, evalDir,
      ContinuousMultilinearMap.apply_apply] using hraw
  have hscalar : ContDiff ℝ n
      (fun q : (P × ℝ) × ℝ ↦ 1 - q.2) := by
    fun_prop
  have hG : ContDiff ℝ n G.uncurry := by
    change ContDiff ℝ n (fun q ↦
      (1 - q.2) • iteratedFDeriv ℝ 2 f (line q) (fun _ ↦ e))
    exact hscalar.smul heval
  have hInt : ContDiff ℝ n (fun p ↦ ∫ t in 0..1, G p t) :=
    contDiff_intervalIntegral_of_contDiff hG
  change ContDiff ℝ n (fun p : P × ℝ ↦ ∫ t in 0..1,
    (1 - t) • iteratedFDeriv ℝ 2 f
      ((p.1, 0) + t • (p.2 • (0, 1))) (fun _ ↦ (0, 1)))
  simpa only [G, e] using hInt

/-- Local version.  A compactly supported global representative of the
germ makes all line segments in the explicit coefficient agree on a common
neighborhood of zero amplitude. -/
theorem contDiffAt_parameterizedSecondOrderHadamardCoefficient
    {n : ℕ} {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 2) f (p₀, 0)) :
    ContDiffAt ℝ n
      (parameterizedSecondOrderHadamardCoefficient f) (p₀, 0) := by
  obtain ⟨g, hg, hgf⟩ :=
    ProofProject.ContDiffAt.exists_contDiff_eventuallyEq hf
  rcases mem_nhds_iff.1 hgf with ⟨u, hu, huOpen, hbase⟩
  let e : P × ℝ := (0, 1)
  let line : ((P × ℝ) × ℝ) → P × ℝ := fun q ↦
    (q.1.1, 0) + q.2 • (q.1.2 • e)
  have hline : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      ∀ t ∈ Icc (0 : ℝ) 1, line (p, t) ∈ u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (((p₀, 0), t)) := by
      dsimp [line, e]
      fun_prop
    have hmem : line ((p₀, 0), t) ∈ u := by
      simpa [line, e] using hbase
    exact hcont (huOpen.mem_nhds hmem)
  have hcoeff :
      parameterizedSecondOrderHadamardCoefficient f
        =ᶠ[nhds (p₀, 0)]
      parameterizedSecondOrderHadamardCoefficient g := by
    filter_upwards [hline] with p hp
    unfold parameterizedSecondOrderHadamardCoefficient
      secondOrderHadamardCoefficient
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le zero_le_one] using ht
    have hmem : line (p, t) ∈ u := hp t ht'
    have hlocal : g =ᶠ[nhds (line (p, t))] f :=
      Filter.mem_of_superset (huOpen.mem_nhds hmem) hu
    have hd2 : iteratedFDeriv ℝ 2 g (line (p, t)) =
        iteratedFDeriv ℝ 2 f (line (p, t)) :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hlocal 2).eq_of_nhds
    change (1 - t) • iteratedFDeriv ℝ 2 f
        ((p.1, 0) + t • (p.2 • e)) (fun _ ↦ e) =
      (1 - t) • iteratedFDeriv ℝ 2 g
        ((p.1, 0) + t • (p.2 • e)) (fun _ ↦ e)
    rw [show (p.1, 0) + t • (p.2 • e) = line (p, t) by rfl, ← hd2]
  exact (contDiff_parameterizedSecondOrderHadamardCoefficient hg).contDiffAt
    |>.congr_of_eventuallyEq hcoeff

end

end ProofProject
