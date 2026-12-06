module

public import RestartedCG.QuarticExampleTimeCoefficientStatement
public import RestartedCG.QuarticExampleNormalizedTimeJet

@[expose] public section


open Filter Set
open scoped ContDiff Topology

namespace ForsytheCG

open ProofProject

private theorem timeDerivativeOnLine
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Y) (b v : X) (k : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ k F (b + t • v)) :
    iteratedDeriv k (fun s : ℝ ↦ F (b + s • v)) t =
      iteratedFDeriv ℝ k F (b + t • v) (fun _ ↦ v) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    obtain ⟨U, hU, ht, hFU⟩ := hf.contDiffOn' (le_refl _) (by simp)
    have hFU' : ContDiffOn ℝ (k + 1 : ℕ) F U := by simpa using hFU
    have he : ContinuousAt (fun s : ℝ ↦ b + s • v) t := by fun_prop
    have hEq : (iteratedDeriv k (fun s : ℝ ↦ F (b + s • v))) =ᶠ[𝓝 t]
        (fun s : ℝ ↦ iteratedFDeriv ℝ k F (b + s • v) (fun _ ↦ v)) := by
      filter_upwards [he.preimage_mem_nhds (hU.mem_nhds ht)] with s hs
      apply ih s
      exact ((hFU' _ hs).contDiffAt (hU.mem_nhds hs)).of_le (by simp)
    rw [hEq.deriv_eq]
    exact hf.deriv_fderiv_add_smul

theorem prescribedPhysicalTimeCoefficient : PrescribedPhysicalTimeCoefficient := by
  intro α c v qStar omega d hd q hq z ha hz k hk
  let F := prescribedConjugatedReturn d ∘ prescribedNormalizedTimeArgument
  let b : PrescribedWeightTimePoint := (0, q, z)
  let vB : PrescribedWeightTimePoint := (prescribedTimeMagnitude, 0)
  have hB : 0 < prescribedTimeMagnitude := by unfold prescribedTimeMagnitude supplementDyadic; positivity
  have ht : |(0 : ℝ)| ≤ supplementDyadic (-2000000) := by simp [supplementDyadic]
  have hf : ContDiffAt ℝ k F b := by
    have hh := (prescribedNormalizedTimeReturnJet α c v qStar omega hd q hq 0 z ha hz ht).1
    simpa only [mul_zero] using hh.of_le (by exact_mod_cast hk)
  have hb : b + (0 : ℝ) • vB = b := by simp
  have hcurve (t : ℝ) : F (b + t • vB) = prescribedConjugatedReturn d (q, prescribedWeightScale t z) := by
    have harg : prescribedNormalizedTimeArgument (b + t • vB) = (q, prescribedWeightScale t z) := by
      simp [b, vB, prescribedNormalizedTimeArgument, smul_eq_mul, hB.ne']
    exact congrArg (prescribedConjugatedReturn d) harg
  have he := timeDerivativeOnLine F b vB k 0 (by rw [hb]; exact hf)
  rw [hb] at he
  have hFun : (fun t : ℝ ↦ F (b + t • vB)) =
      (fun t : ℝ ↦ prescribedConjugatedReturn d (q, prescribedWeightScale t z)) := funext hcurve
  rw [hFun] at he
  rw [he]
  have hv : vB = prescribedTimeMagnitude • ((1, 0) : PrescribedWeightTimePoint) := by
    simp [vB, smul_eq_mul]
  simp only [prescribedTimeTaylorCoefficient, hv, ContinuousMultilinearMap.map_smul_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul, mul_comm, F, b]

end ForsytheCG
