module

public import ProofProject.FiveNodeEndpointBounds
public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Asymptotic regularity on a five-node completion face

The recovery identity removes the apparent endpoint singularity.  Once the
two limiting cubics complete all five retained nodes, the reciprocal normal
tends to zero and every ratio `w_i / (lambda_i - theta)` stays uniformly away
from zero.  This is the only endpoint input needed by the small-normal sign
argument.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

private theorem fiveNode_limit_reciprocal_sum_zero
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hH : 0 < H)
    (hcompletion : ∀ i : Fin 5,
      threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) = H) :
    (∑ i : Fin 5, fiveNodeNodalWeight lam i /
      threeStepLimitEval cEven (lam i)) = 0 := by
  have hP (i : Fin 5) : threeStepLimitEval cEven (lam i) ≠ 0 := by
    intro hi
    have hc := hcompletion i
    rw [hi, zero_mul] at hc
    exact hH.ne' hc.symm
  calc
    (∑ i : Fin 5, fiveNodeNodalWeight lam i /
        threeStepLimitEval cEven (lam i)) =
        (∑ i : Fin 5, fiveNodeNodalWeight lam i *
          threeStepLimitEval cOdd (lam i)) / H := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply (div_eq_div_iff (hP i) hH.ne').2
      rw [← hcompletion i]
      ring
    _ = 0 := by
      rw [show (∑ i : Fin 5, fiveNodeNodalWeight lam i *
          threeStepLimitEval cOdd (lam i)) = 0 by
        simpa [threeStepLimitEval] using
          lagrange_five_generalMonicEval_sum_zero hlam cOdd]
      simp

/-- On a positive five-node tail whose limiting cubics complete all five
nodes, the reciprocal moment normal tends to zero. -/
theorem fiveNodeOrbit_momentNormal_tendsto_zero
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → Fin 5 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    (henergy : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hcompletion : ∀ i : Fin 5,
      threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) = H) :
    Tendsto
      (fun n ↦ fiveNodeMomentNormal lam (spectralWeight (y (2 * n)))
        (fiveNodePivot lam (spectralWeight (y (2 * n)))))
      atTop (nhds 0) := by
  have hnormal (n : ℕ) :
      fiveNodeMomentNormal lam (spectralWeight (y (2 * n)))
          (fiveNodePivot lam (spectralWeight (y (2 * n)))) =
        threeStepEnergy lam (y (2 * n)) *
          ∑ i : Fin 5, fiveNodeNodalWeight lam i /
            threeStepEval lam (y (2 * n)) (lam i) := by
    have hw (i : Fin 5) : 0 < spectralWeight (y (2 * n)) i := by
      exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
    have heval (i : Fin 5) : threeStepEval lam (y (2 * n)) (lam i) ≠ 0 := by
      intro hi
      have hnext := isThreeStepSpectralBlock_eq (hblock (2 * n)) i
      rw [hi] at hnext
      norm_num at hnext
      exact hnonzero (2 * n + 1) i hnext
    have horth : ∀ j : Fin 3,
        ∑ i : Fin 5, spectralWeight (y (2 * n)) i *
          generalMonicEval 3 (threeStepCoefficients lam (y (2 * n)))
            (lam i) * lam i ^ (j : ℕ) = 0 := by
      intro j
      simpa [threeStepEval] using
        isThreeStepSpectralBlock_orthogonal (hblock (2 * n)) j
    have hreg := fiveNodeMomentNormal_eq_regularNormal hlam hw horth
      (isThreeStepSpectralBlock_energy_pos (hblock (2 * n)))
      (by simpa [threeStepEval] using heval)
    simpa only [fiveNodeRegularNormal, threeStepEnergy, cubicMonicEnergy,
      generalMonicEnergy, threeStepEval] using hreg
  have hsum : Tendsto
      (fun n ↦ ∑ i : Fin 5, fiveNodeNodalWeight lam i /
        threeStepEval lam (y (2 * n)) (lam i))
      atTop
      (nhds (∑ i : Fin 5, fiveNodeNodalWeight lam i /
        threeStepLimitEval cEven (lam i))) := by
    apply tendsto_finsetSum
    intro i _
    have hPi : threeStepLimitEval cEven (lam i) ≠ 0 := by
      intro hi
      have hc := hcompletion i
      rw [hi, zero_mul] at hc
      exact hHpos.ne' hc.symm
    exact tendsto_const_nhds.div
      (by simpa [threeStepEval] using
        tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)) hPi
  have henergyEven : Tendsto (fun n ↦ threeStepEnergy lam (y (2 * n)))
      atTop (nhds H) := by
    simpa [threeStepOrbitEnergy, Function.comp_def] using
      henergy.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  rw [fiveNode_limit_reciprocal_sum_zero hlam hHpos hcompletion] at hsum
  have ht := henergyEven.mul hsum
  have heq : (fun n ↦ threeStepEnergy lam (y (2 * n)) *
      ∑ i : Fin 5, fiveNodeNodalWeight lam i /
        threeStepEval lam (y (2 * n)) (lam i)) =ᶠ[atTop]
      (fun n ↦ fiveNodeMomentNormal lam (spectralWeight (y (2 * n)))
        (fiveNodePivot lam (spectralWeight (y (2 * n))))) :=
    Eventually.of_forall fun n ↦ (hnormal n).symm
  simpa only [mul_zero] using ht.congr' heq

/-- The five recovery ratios have one common positive lower bound on a late
tail.  The bound is existential because only its positivity is used later. -/
theorem fiveNodeOrbit_eventually_ratio_lower_bound
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → Fin 5 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {cEven : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    (henergy : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hPeval : ∀ i : Fin 5, threeStepLimitEval cEven (lam i) ≠ 0) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ᶠ n in atTop, ∀ i : Fin 5,
      s0 ≤ |spectralWeight (y (2 * n)) i /
        (lam i - fiveNodePivot lam (spectralWeight (y (2 * n))))| := by
  let L : Fin 5 → ℝ := fun i ↦
    H * fiveNodeNodalWeight lam i / threeStepLimitEval cEven (lam i)
  have hLpos (i : Fin 5) : 0 < |L i| := by
    apply abs_pos.mpr
    exact div_ne_zero
      (mul_ne_zero hHpos.ne' (fiveNode_nodalWeight_ne_zero hlam i))
      (hPeval i)
  let values : Finset ℝ := Finset.univ.image fun i : Fin 5 ↦ |L i|
  have hvalues : values.Nonempty := by
    exact ⟨|L 0|, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let m : ℝ := values.min' hvalues
  have hmpos : 0 < m := by
    have hmmem : m ∈ values := Finset.min'_mem values hvalues
    rw [Finset.mem_image] at hmmem
    obtain ⟨i, -, hi⟩ := hmmem
    rw [← hi]
    exact hLpos i
  have hmle (i : Fin 5) : m ≤ |L i| := by
    exact Finset.min'_le values |L i|
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have henergyEven : Tendsto (fun n ↦ threeStepEnergy lam (y (2 * n)))
      atTop (nhds H) := by
    simpa [threeStepOrbitEnergy, Function.comp_def] using
      henergy.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  have hratioTendsto (i : Fin 5) : Tendsto
      (fun n ↦ spectralWeight (y (2 * n)) i /
        (lam i - fiveNodePivot lam (spectralWeight (y (2 * n)))))
      atTop (nhds (L i)) := by
    have hevalTendsto : Tendsto
        (fun n ↦ threeStepEval lam (y (2 * n)) (lam i)) atTop
        (nhds (threeStepLimitEval cEven (lam i))) := by
      simpa [threeStepEval] using
        tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)
    have hrhs : Tendsto
        (fun n ↦ threeStepEnergy lam (y (2 * n)) *
          fiveNodeNodalWeight lam i /
            threeStepEval lam (y (2 * n)) (lam i))
        atTop (nhds (L i)) := by
      convert (henergyEven.mul tendsto_const_nhds).div hevalTendsto
        (hPeval i) using 1 <;> rfl
    apply hrhs.congr'
    filter_upwards [] with n
    have hw (j : Fin 5) : 0 < spectralWeight (y (2 * n)) j := by
      exact sq_pos_of_ne_zero (hnonzero (2 * n) j)
    have heval (j : Fin 5) : threeStepEval lam (y (2 * n)) (lam j) ≠ 0 := by
      intro hj
      have hnext := isThreeStepSpectralBlock_eq (hblock (2 * n)) j
      rw [hj] at hnext
      norm_num at hnext
      exact hnonzero (2 * n + 1) j hnext
    have horth : ∀ j : Fin 3,
        ∑ k : Fin 5, spectralWeight (y (2 * n)) k *
          generalMonicEval 3 (threeStepCoefficients lam (y (2 * n)))
            (lam k) * lam k ^ (j : ℕ) = 0 := by
      intro j
      simpa [threeStepEval] using
        isThreeStepSpectralBlock_orthogonal (hblock (2 * n)) j
    have hrec := fiveNode_cubic_recovery_pivot hlam hw horth
      (isThreeStepSpectralBlock_energy_pos (hblock (2 * n))) i
    have hgap : lam i - fiveNodePivot lam (spectralWeight (y (2 * n))) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hrec
      exact (mul_ne_zero (hw i).ne' (heval i)) hrec
    field_simp [hgap, heval i]
    simpa [threeStepEnergy, cubicMonicEnergy, generalMonicEnergy,
      threeStepEval, mul_comm] using hrec.symm
  refine ⟨m / 2, by linarith, ?_⟩
  have hlate (i : Fin 5) : ∀ᶠ n in atTop,
      m / 2 ≤ |spectralWeight (y (2 * n)) i /
        (lam i - fiveNodePivot lam (spectralWeight (y (2 * n))))| := by
    have habs := (continuous_abs.tendsto (L i)).comp (hratioTendsto i)
    have hnear : ∀ᶠ x : ℝ in nhds |L i|, m / 2 < x :=
      eventually_gt_nhds (lt_of_lt_of_le (by linarith) (hmle i))
    exact (habs.eventually hnear).mono fun _ hn ↦ hn.le
  simpa only [Filter.eventually_all] using fun i ↦ hlate i

end

end ProofProject
