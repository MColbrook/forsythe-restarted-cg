module

public import RestartedCG.PeriodicLinearStatement

@[expose] public section


namespace ForsytheCG

/-- The integrating factor makes the derivative zero. A positive period
then forces the constant in the homogeneous solution to vanish. -/
private theorem zero_of_periodic_self_derivative {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {T : ℝ} (hT : 0 < T) (hperiod : Function.Periodic y T)
    (hderiv : ∀ t, HasDerivAt y (y t) t) :
    ∀ t, y t = 0 := by
  let z : ℝ → E := fun t ↦ Real.exp (-t) • y t
  have hz (t : ℝ) : HasDerivAt z 0 t := by
    have hx : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    change HasDerivAt ((fun s : ℝ ↦ Real.exp (-s)) • y) 0 t
    simpa only [neg_smul, add_neg_cancel] using hx.smul (hderiv t)
  intro t
  have heq : z t = z (t + T) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt) (fun s ↦ (hz s).deriv) t (t + T)
  dsimp only [z] at heq
  rw [hperiod t] at heq
  have hnorm := congrArg norm heq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hnorm
  have hexp : Real.exp (-(t + T)) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
  by_contra hy
  have hpos : 0 < ‖y t‖ := norm_pos_iff.mpr hy
  exact (mul_lt_mul_of_pos_right hexp hpos).ne hnorm.symm

theorem periodicLinearUniqueness : PeriodicLinearUniqueness := by
  intro E _ _ f x y T hT hx hy hdx hdy
  have hper : Function.Periodic (fun t ↦ x t - y t) T := by
    intro t
    simp only [hx t, hy t]
  have hd (t : ℝ) : HasDerivAt (fun s ↦ x s - y s) (x t - y t) t := by
    change HasDerivAt (x - y) (x t - y t) t
    simpa only [add_sub_add_right_eq_sub] using (hdx t).sub (hdy t)
  funext t
  exact sub_eq_zero.mp (zero_of_periodic_self_derivative hT hper hd t)

open MeasureTheory in
theorem periodicLinearSolution : PeriodicLinearSolution := by
  intro E _ _ _ f T hT hf hper
  let c : ℝ := (Real.exp (-T) - 1)⁻¹
  let g : ℝ → E := fun s ↦ Real.exp (-s) • f s
  let J : ℝ → E := fun t ↦ ∫ s in t..t + T, g s
  let x : ℝ → E := fun t ↦ (c * Real.exp t) • J t
  have hg : Continuous g := (Real.continuous_exp.comp continuous_neg).smul hf
  have hshift (s : ℝ) : g (s + T) = Real.exp (-T) • g s := by
    dsimp [g]
    rw [hper s, neg_add, Real.exp_add, smul_smul, mul_comm (Real.exp (-s))]
  have hxPeriod : Function.Periodic x T := by
    intro t
    have hJshift : J (t + T) = Real.exp (-T) • J t := by
      dsimp only [J]
      rw [← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_smul]
      simp only [hshift]
    dsimp only [x]
    rw [hJshift, smul_smul, Real.exp_add]
    congr 1
    rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hc0 : Real.exp (-T) - 1 ≠ 0 := by
    have hh : Real.exp (-T) < Real.exp 0 := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hT)
    exact ne_of_lt (sub_neg.mpr (by simpa using hh))
  have hxEq (t : ℝ) : HasDerivAt x (x t + f t) t := by
    let G : ℝ → E := fun u ↦ ∫ s in 0..u, g s
    have hG (v : ℝ) : HasDerivAt G (g v) v :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 v)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hJ : HasDerivAt J (g (t + T) - g t) t := by
      have htrans : HasDerivAt (fun s : ℝ ↦ s + T) 1 t :=
        (hasDerivAt_id t).add_const T
      have hd1 : HasDerivAt (fun s : ℝ ↦ G (s + T)) (g (t + T)) t := by
        simpa only [Function.comp_def, one_smul] using (hG (t + T)).scomp t htrans
      have hJdef : (fun s ↦ G (s + T)) - G = J := by
        funext s
        exact intervalIntegral.integral_interval_sub_left
          (hg.intervalIntegrable 0 (s + T)) (hg.intervalIntegrable 0 s)
      rw [← hJdef]
      exact hd1.sub (hG t)
    have hcExp : HasDerivAt (fun s ↦ c * Real.exp s) (c * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul c
    have hterm : (c * Real.exp t) • (g (t + T) - g t) = f t := by
      have hgDiff : g (t + T) - g t = (Real.exp (-T) - 1) • g t := by
        rw [hshift, sub_smul, one_smul]
      rw [hgDiff]
      dsimp only [g]
      rw [smul_smul, smul_smul]
      have he : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have heq : (c * Real.exp t) * (Real.exp (-T) - 1) * Real.exp (-t) = 1 := by
        dsimp only [c]
        calc
          _ = ((Real.exp (-T) - 1)⁻¹ * (Real.exp (-T) - 1)) *
              (Real.exp t * Real.exp (-t)) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hc0, he, one_mul]
      rw [heq, one_smul]
    change HasDerivAt ((fun s ↦ c * Real.exp s) • J) (x t + f t) t
    simpa only [x, hterm, add_comm (f t)] using hcExp.smul hJ
  refine ⟨x, ⟨hxPeriod, hxEq⟩, ?_⟩
  intro y hy
  exact periodicLinearUniqueness E f y x T hT hy.1 hxPeriod hy.2 hxEq

end ForsytheCG
