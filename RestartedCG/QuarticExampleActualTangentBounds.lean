module

public import RestartedCG.QuarticExampleActualTangentBoundsStatement
public import RestartedCG.QuarticExampleActualScalarRateBounds
public import RestartedCG.QuarticExampleTangentReconstruction
public import RestartedCG.QuarticExampleLiftRootBounds
public import ProofProject.RestartFourRootBranchConstruction

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedActualExternalRootBoxes (hb : RestartFourCriticalAlphaBounds)
    (q : ℝ) (hq : q ∈ restartFourQInterval) :
    let x := restartFourExternalRoot (restartFourBranchSelectedData hb) q
    (-3 < x 0 ∧ x 0 < -2) ∧ (2 < x 1 ∧ x 1 < 3) := by
  let x := restartFourExternalRoot (restartFourBranchSelectedData hb) q
  change (-3 < x 0 ∧ x 0 < -2) ∧ (2 < x 1 ∧ x 1 < 3)
  have h₀ := (restartFourPlusRootBranch_spec hq (1 : Fin 8)).1
  have h₁ := (restartFourPlusRootBranch_spec hq (6 : Fin 8)).1
  change restartFourPlusRootLower 1 < x 0 ∧ x 0 < restartFourPlusRootUpper 1 at h₀
  change restartFourPlusRootLower 6 < x 1 ∧ x 1 < restartFourPlusRootUpper 6 at h₁
  refine ⟨⟨(show (-3 : ℝ) ≤ restartFourPlusRootLower 1 from ?_).trans_lt h₀.1, h₀.2.trans_le ?_⟩,
    ⟨(show (2 : ℝ) ≤ restartFourPlusRootLower 6 from ?_).trans_lt h₁.1, h₁.2.trans_le ?_⟩⟩
  · change (-3 : ℝ) ≤ -5005911073587099 / 2147483648000000
    norm_num
  · change (-2502955536793543 : ℝ) / 1073741824000000 ≤ -2
    norm_num
  · change (2 : ℝ) ≤ 4705817969910359 / 2147483648000000
    norm_num
  · change (117645449247759 : ℝ) / 53687091200000 ≤ 3
    norm_num

set_option maxHeartbeats 800000 in
theorem prescribedActualTangentBounds : PrescribedActualTangentBounds := by
  intro hb
  dsimp only
  intro hd q hq
  let d := restartFourBranchSelectedData hb
  let a := d.alpha q
  let x := restartFourExternalRoot d q
  let Δ := restartFourDelta d q
  let H := restartFourH d q
  let C₀ := restartFourC
  have hC : (1 : ℝ) / 4 ≤ C₀ := by norm_num [C₀, restartFourC]
  have hC₁ : C₀ ≤ 1 := by norm_num [C₀, restartFourC]
  have hCpos : 0 < C₀ := by linarith only [hC]
  obtain ⟨_, _, _, _, ht, hAll, _⟩ := hd
  have hMono := (hAll q hq).1.1
  obtain ⟨_, hPlus, hFactor, ha, _, _, _, hCore, _⟩ := hAll q hq
  obtain ⟨hx0, hx1⟩ := prescribedActualExternalRootBoxes hb q hq
  change -3 < x 0 ∧ x 0 < -2 at hx0
  change 2 < x 1 ∧ x 1 < 3 at hx1
  have hX (g : Fin 2) : |x g| ≤ 5 := by
    fin_cases g
    · change |x 0| ≤ 5
      exact abs_le.mpr ⟨by linarith only [hx0.1], by linarith only [hx0.2]⟩
    · change |x 1| ≤ 5
      exact abs_le.mpr ⟨by linarith only [hx1.1], by linarith only [hx1.2]⟩
  have hxGap : 1 ≤ |x 1 - x 0| :=
    (show (1 : ℝ) ≤ x 1 - x 0 by linarith only [hx0.2, hx1.1]).trans (le_abs_self _)
  have hm (j : Fin 2) : |restartFourRemovedRoot d q j| ≤ 5 := by
    have hlo : restartFourCoreIndex 0 ≤ restartFourRemovedIndex j := by fin_cases j <;> decide
    have hhi : restartFourRemovedIndex j ≤ restartFourCoreIndex 5 := by fin_cases j <;> decide
    have hl := hMono.monotone hlo
    have hr := hMono.monotone hhi
    change restartFourCoreRoot d q 0 ≤ restartFourRemovedRoot d q j at hl
    change restartFourRemovedRoot d q j ≤ restartFourCoreRoot d q 5 at hr
    exact abs_le.mpr ⟨by linarith only [hl, (hCore 0).2.2.1], hr.trans (hCore 5).2.2.2.le⟩
  have hH (g : Fin 2) : |H.eval (x g)| ≤ 100 := by
    change |(restartFourH d q).eval (x g)| ≤ _
    rw [restartFourH, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦
      (abs_sub _ _).trans (by linarith only [hX g, hm i] : _ ≤ (10 : ℝ)))).trans (by norm_num)
  have hδ (g : Fin 2) : (1 : ℝ) / 256 ≤ |Δ.eval (x g)| := by
    have hZero : (restartFourFplus q).eval (x g) = 0 := by
      rw [hPlus.2, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (restartFourExternalIndex g))
      simp [x, restartFourExternalRoot, d]
    simp only [restartFourFplus, eval_add, eval_mul, eval_C] at hZero
    have hProd : H.eval (x g) * Δ.eval (x g) = -2 * C₀ := by
      rw [← eval_mul, ← show restartFourFminus q = H * Δ from hFactor]
      simp only [restartFourFminus, eval_sub, eval_mul, eval_C, C₀]
      linarith only [hZero]
    have h := congrArg abs hProd
    rw [abs_mul, show (-2 : ℝ) * C₀ = -(2 * C₀) by ring,
      abs_neg, abs_of_pos (by positivity : 0 < (2 : ℝ) * C₀)] at h
    have hUpper := mul_le_mul_of_nonneg_right (hH g) (abs_nonneg (Δ.eval (x g)))
    linarith only [h, hUpper, hC]
  have hP (g : Fin 2) : |restartFourP.eval (x g)| ≤ (2 : ℝ) ^ 13 := by
    rw [restartFourP, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦
      (abs_sub _ _).trans (by
        have hi := (prescribedLiftRootSeparation q hq a ha i).1
        linarith only [hX g, hi] : _ ≤ (9 : ℝ)))).trans (by norm_num)
  have hV₀ (b : ℝ) (g : Fin 2) :
      d.tangent q b g 0 = 4 * (restartFourP.eval (x g) ^ 2 + C₀) := by
    change 4 * (restartFourPScalar (restartFourExternalScalar q g) ^ 2 + C₀) = _
    rw [restartFourPScalar_eq_eval, restartFourExternalScalar_eq_root]
    rfl
  have hB₀ (b : ℝ) (g : Fin 2) : |d.tangent q b g 0| ≤ (2 : ℝ) ^ 29 := by
    rw [hV₀ b g, abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hP g) 2
    rw [sq_abs] at h
    linarith only [h, hC₁]
  have hD₀ (g : Fin 2) : deriv (fun b ↦ d.tangent q b g 0) a = 0 := by
    rw [show (fun b ↦ d.tangent q b g 0) =
      (fun _ : ℝ ↦ 4 * (restartFourP.eval (x g) ^ 2 + C₀)) from funext (fun b ↦ hV₀ b g)]
    simp
  have hDifferentiable : DifferentiableAt ℝ (fun b ↦ d.tangent q b) a := by
    have hPair : DifferentiableAt ℝ (fun b : ℝ ↦ (q, b)) a :=
      (differentiableAt_const (c := q)).prodMk differentiableAt_id
    exact (ht (q, a) ⟨hq, ha⟩).differentiableAt.comp a hPair
  obtain ⟨hMass, hRate⟩ := prescribedActualScalarRateBounds hb q hq
  have hEntry (g : Fin 2) (j : Fin 3) : |d.tangent q a g j| ≤ (2 : ℝ) ^ 43 :=
    prescribedTangentReconstruction C₀ x (fun h ↦ Δ.eval (x h))
      (fun h ↦ restartFourTangentRate d q a h g) (d.tangent q a g)
      hCpos hC₁ hX hxGap hδ (hB₀ a g)
      (fun h ↦ (hRate h g).1.trans (by norm_num)) (fun _ ↦ rfl) j
  have hEntry' (g : Fin 2) (j : Fin 3) :
      |deriv (fun b ↦ d.tangent q b g j) a| ≤ (2 : ℝ) ^ 43 := by
    let W (l : Fin 3) := deriv (fun b ↦ d.tangent q b g l) a
    have hW (l : Fin 3) : HasDerivAt (fun b ↦ d.tangent q b g l) (W l) a :=
      (differentiableAt_pi.mp (differentiableAt_pi.mp hDifferentiable g) l).hasDerivAt
    have hFormula (h : Fin 2) :
        deriv (fun b ↦ restartFourTangentRate d q b h g) a =
          (-2 / C₀) * (Δ.eval (x h) * (W 2 * x h + W 1) + 2 * W 0) := by
      exact (((((hW 2).mul_const (x h)).add (hW 1)).const_mul (Δ.eval (x h))).add
        ((hW 0).const_mul 2)).const_mul (-2 / C₀) |>.deriv
    exact prescribedTangentReconstruction C₀ x (fun h ↦ Δ.eval (x h))
      (fun h ↦ deriv (fun b ↦ restartFourTangentRate d q b h g) a) W
      hCpos hC₁ hX hxGap hδ (by change |deriv (fun b ↦ d.tangent q b g 0) a| ≤ _; rw [hD₀]; norm_num)
      (fun h ↦ (hRate h g).2) hFormula j
  have hWeighted (V : Fin 2 → ℝ) (hV : ∀ g, |V g| ≤ (2 : ℝ) ^ 43) :
      |∑ g : Fin 2, d.amplitude q g * V g| ≤ (2 : ℝ) ^ 44 := by
    calc
      _ ≤ ∑ g : Fin 2, |d.amplitude q g * V g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g : Fin 2, (2 : ℝ) ^ 43 := Finset.sum_le_sum fun g _ ↦ by
        rw [abs_mul, abs_of_pos (hMass g).1]
        simpa only [one_mul] using
          mul_le_mul (hMass g).2.le (hV g) (abs_nonneg _) zero_le_one
      _ = _ := by norm_num [Fin.sum_univ_two]
  exact ⟨fun g j ↦ ⟨hEntry g j, hEntry' g j⟩,
    fun j ↦ by simpa only [abs_neg] using hWeighted _ (fun g ↦ hEntry g j),
    fun j ↦ hWeighted _ (fun g ↦ hEntry' g j)⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedActualTangentBounds
