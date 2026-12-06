module

public import ProofProject.SmoothFirstOrderDivision
public import ProofProject.SmoothHadamardDivision

@[expose] public section


/-!
# Finite smoothness of the first-order parameterized Hadamard quotient

This is the one-order analogue of `SmoothHadamardRegularity`.  It is useful
when a smooth germ vanishing on a coordinate face must be divided by that
coordinate without losing control of the quotient's differentiability.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Interval

set_option maxHeartbeats 2400000

variable {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Globally, the parameterized first-order Hadamard coefficient of a
`C^(n+1)` function is `C^n`. -/
theorem contDiff_parameterizedFirstOrderHadamardCoefficient_of_order
    {n : ℕ} {f : P × ℝ → F}
    (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (parameterizedFirstOrderHadamardCoefficient f) := by
  let e : P × ℝ := (0, 1)
  let line : ((P × ℝ) × ℝ) → P × ℝ := fun q ↦
    (q.1.1, 0) + q.2 • (q.1.2 • e)
  have hdf : ContDiff ℝ n (fderiv ℝ f) := by
    exact hf.fderiv_right (m := n) (by norm_num)
  have hline : ContDiff ℝ n line := by
    dsimp [line, e]
    fun_prop
  have hdfline : ContDiff ℝ n (fun q ↦ fderiv ℝ f (line q)) := by
    simpa only [Function.comp_def] using hdf.comp hline
  let evalDir : ((P × ℝ) →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F e
  have hG : ContDiff ℝ n (fun q : (P × ℝ) × ℝ ↦
      fderiv ℝ f (line q) e) := by
    have hraw := evalDir.contDiff.comp hdfline
    simpa only [Function.comp_def, evalDir,
      ContinuousLinearMap.apply_apply] using hraw
  have hInt : ContDiff ℝ n (fun p : P × ℝ ↦
      ∫ t in 0..1, fderiv ℝ f (line (p, t)) e) :=
    contDiff_intervalIntegral_of_contDiff hG
  change ContDiff ℝ n (fun p : P × ℝ ↦ ∫ t in 0..1,
    fderiv ℝ f ((p.1, 0) + t • (p.2 • (0, 1))) (0, 1))
  simpa only [line, e, parameterizedFirstOrderHadamardCoefficient,
    firstOrderHadamardCoefficient] using hInt

/-- Local finite-regularity version at zero amplitude. -/
theorem contDiffAt_parameterizedFirstOrderHadamardCoefficient
    {n : ℕ} {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 1) f (p₀, 0)) :
    ContDiffAt ℝ n
      (parameterizedFirstOrderHadamardCoefficient f) (p₀, 0) := by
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
      parameterizedFirstOrderHadamardCoefficient f
        =ᶠ[nhds (p₀, 0)]
      parameterizedFirstOrderHadamardCoefficient g := by
    filter_upwards [hline] with p hp
    unfold parameterizedFirstOrderHadamardCoefficient
      firstOrderHadamardCoefficient
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le zero_le_one] using ht
    have hmem : line (p, t) ∈ u := hp t ht'
    have hlocal : g =ᶠ[nhds (line (p, t))] f :=
      Filter.mem_of_superset (huOpen.mem_nhds hmem) hu
    have hd1 : fderiv ℝ g (line (p, t)) = fderiv ℝ f (line (p, t)) :=
      hlocal.fderiv_eq
    change fderiv ℝ f
        ((p.1, 0) + t • (p.2 • e)) e =
      fderiv ℝ g ((p.1, 0) + t • (p.2 • e)) e
    rw [show (p.1, 0) + t • (p.2 • e) = line (p, t) by rfl,
      hd1]
  exact
    (contDiff_parameterizedFirstOrderHadamardCoefficient_of_order hg).contDiffAt
      |>.congr_of_eventuallyEq hcoeff

end

end ProofProject
