module

public import RestartedCG.QuarticExampleLiteralNewtonStatement
public import RestartedCG.QuarticExampleDerivatives

@[expose] public section


open MeasureTheory Set Filter

namespace ForsytheCG

theorem prescribedLiteralHopfNewton : PrescribedLiteralHopfNewton := by
  intro X Z _ _ _ _ _ G equilibrium qStar omega profiles
  dsimp only
  intro D₀ Du Dε Duu Duε hD₀ hCenter hBase hmem hε hU hUU hUε
  let H := prescribedHopfOperator G equilibrium qStar omega profiles
  let R := prescribedHopfPointwise G equilibrium qStar omega profiles
  obtain ⟨u, ⟨hRadius, hu⟩, hUnique⟩ :=
    prescribedHopfDerivativeContraction (X × ℝ × ℝ) (PrescribedStateL2 Z)
      H D₀ Du Dε Duu Duε hD₀ hCenter hBase hε hU hUU hUε
  have hUmem : u ∈ Metric.closedBall (0 : X × ℝ × ℝ) prescribedHopfRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRadius
  have huMem := hmem u hUmem
  have hRep : (H u prescribedAmplitude : PrescribedPeriodCircle → Z) =ᵐ[volume] R u prescribedAmplitude := by
    unfold H prescribedHopfOperator
    rw [dif_pos huMem]
    exact huMem.coeFn_toLp
  have hZero : ∀ᵐ t ∂(volume : Measure PrescribedPeriodCircle), R u prescribedAmplitude t = 0 := by
    filter_upwards [hRep, (Lp.coeFn_zero (E := Z) (p := 2) (μ := volume))] with t ht h0
    rw [← ht, hu]
    exact h0
  exact ⟨u, ⟨hRadius, hu, hZero⟩, fun v hv ↦ hUnique v ⟨hv.1, hv.2.1⟩⟩

theorem prescribedHopfRayEquation : PrescribedHopfRayEquation := by
  intro X Z _ _ _ G equilibrium qStar omega profiles u ε
  dsimp only
  intro hBase hDiff hZero
  let f := prescribedTranslatedField G equilibrium qStar u.2.1
  let W (t : PrescribedPeriodCircle) := profiles.mode t + profiles.perturbation u.1 t
  let Wprime (t : PrescribedPeriodCircle) := profiles.modeDerivative t + profiles.perturbationDerivative u.1 t
  have hRay (t : PrescribedPeriodCircle) :
      ε • (∫ s in (0 : ℝ)..1, fderiv ℝ f ((s * ε) • W t) (W t)) = f (ε • W t) := by
    let x := W t
    let curve (s : ℝ) := (s * ε) • x
    let P (s : ℝ) := fderiv ℝ f (curve s) x
    have hderiv (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt (f ∘ curve) (ε • P s) s := by
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hcurve : HasDerivAt curve (ε • x) s := by
        simpa only [curve, id_eq, smul_smul, one_mul] using (hasDerivAt_id s).smul_const (ε • x)
      have hf : HasFDerivAt f (fderiv ℝ f (curve s)) (curve s) :=
        ((hDiff t s hs).differentiableAt (by norm_num)).hasFDerivAt
      simpa only [P, map_smul] using hf.comp_hasDerivAt s hcurve
    have hcont : ContinuousOn P (Set.uIcc (0 : ℝ) 1) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hf : ContDiffAt ℝ 1 f (curve s) := hDiff t s hs
      have hFderiv := hf.continuousAt_fderiv (by norm_num)
      have hcurve : ContinuousAt curve s := (continuousAt_id.mul continuousAt_const).smul continuousAt_const
      exact ((hFderiv.comp hcurve).clm_apply continuousAt_const).continuousWithinAt
    have hi : IntervalIntegrable (fun s : ℝ ↦ ε • P s) volume 0 1 :=
      (continuousOn_const.smul hcont).intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
    simpa only [intervalIntegral.integral_smul, Function.comp_def, curve, P, one_mul, zero_mul,
      zero_smul, f, hBase, sub_zero, x] using h
  filter_upwards [hZero] with t ht
  change (omega + u.2.2) • Wprime t - (∫ s in (0 : ℝ)..1, fderiv ℝ f ((s * ε) • W t) (W t)) = 0 at ht
  change (omega + u.2.2) • (ε • Wprime t) = f (ε • W t)
  rw [smul_comm, sub_eq_zero.mp ht, hRay]

end ForsytheCG

#print axioms ForsytheCG.prescribedLiteralHopfNewton
#print axioms ForsytheCG.prescribedHopfRayEquation
