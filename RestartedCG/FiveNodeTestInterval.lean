module

public import RestartedCG.FiveNodeTestIntervalStatement

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace RestartedCG

private noncomputable def finitePolynomialEvaluation (d : ℕ) (w : (Fin (d+1) → ℝ) × ℝ) : ℝ :=
  ∑ i : Fin (d+1), w.1 i * w.2 ^ (i : ℕ)

private theorem continuousFinitePolynomialEvaluation (d : ℕ) : Continuous (finitePolynomialEvaluation d) :=
  continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp continuous_fst).mul (continuous_snd.pow _)

private theorem evalEqFinitePolynomialEvaluation (d : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ d) (z : ℝ) :
    P.eval z = finitePolynomialEvaluation d ((fun i ↦ P.coeff i), z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), finitePolynomialEvaluation, Finset.sum_range]

theorem tendsto_eval_of_tendsto_coefficient (d : ℕ) (P : ℕ → ℝ[X]) (Q : ℝ[X]) (x : ℕ → ℝ) (y : ℝ)
    (hP : ∀ n, (P n).natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hPQ : tendstoPolynomialCoefficients P Q) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ (P n).eval (x n)) atTop (𝓝 (Q.eval y)) := by
  have hPi : Tendsto (fun n (i : Fin (d+1)) ↦ (P n).coeff i) atTop
      (𝓝 (fun i ↦ Q.coeff i)) := tendsto_pi_nhds.mpr fun i ↦ hPQ i
  have hEval := (continuousFinitePolynomialEvaluation d).continuousAt.tendsto.comp (hPi.prodMk_nhds hx)
  rw [evalEqFinitePolynomialEvaluation d Q hQ y]
  apply hEval.congr
  intro n
  exact (evalEqFinitePolynomialEvaluation d (P n) (hP n) (x n)).symm

private theorem coefficientLocalNegativity (s : ℕ) (P : ℕ → ℝ[X]) (Q : ℝ[X]) (α : ℝ)
    (hP : ∀ n, (P n).natDegree ≤ s) (hQ : Q.natDegree ≤ s)
    (hPQ : tendstoPolynomialCoefficients P Q) (hneg : Q.eval α < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ z ∈ Metric.ball α r, (P n).eval z < 0 := by
  let u (n : ℕ) (i : Fin (s+1)) := (P n).coeff i
  let w (i : Fin (s+1)) := Q.coeff i
  have ht : Tendsto u atTop (𝓝 w) := tendsto_pi_nhds.mpr fun i ↦ hPQ i
  have hC := (continuousFinitePolynomialEvaluation s).continuousAt (x := (w, α))
  obtain ⟨r, hr, hfn⟩ := Metric.continuousAt_iff.mp hC (-(Q.eval α)) (neg_pos.mpr hneg)
  refine ⟨r, hr, ?_⟩
  have hNear : ∀ᶠ n in atTop, dist (u n) w < r := ht (Metric.ball_mem_nhds w hr)
  filter_upwards [hNear] with n hn z hz
  have hSearch : dist (u n, z) (w, α) < r := by
    rw [Prod.dist_eq]
    exact max_lt hn hz
  have hClose := hfn hSearch
  rw [← evalEqFinitePolynomialEvaluation s Q hQ α,
    ← evalEqFinitePolynomialEvaluation s (P n) (hP n) z, Real.dist_eq] at hClose
  linarith [(abs_lt.mp hClose).2]

theorem fiveNodeTestInterval : FiveNodeTestInterval := by
  intro s d α β R P K Pe Po hβα he ho hP hPe hPo hE hO hK hBound hCluster
  obtain ⟨re, hre, hNe⟩ := coefficientLocalNegativity s (fun n ↦ P (2*n)) Pe α
    (fun n ↦ hP _) hPe hE he
  obtain ⟨ro, hro, hNo⟩ := coefficientLocalNegativity s (fun n ↦ P (2*n+1)) Po α
    (fun n ↦ hP _) hPo hO ho
  let c := (α + β) / 2
  have hcβ : β < c := by dsimp only [c]; linarith
  have hcα : c < α := by dsimp only [c]; linarith
  have hKevent : ∀ᶠ k in atTop, ∀ x, IsRoot (K k) x → x < c := by
    by_contra hbad
    have hFreq : ∃ᶠ k in atTop, ∃ x, IsRoot (K k) x ∧ c ≤ x := by
      rw [not_eventually] at hbad
      apply hbad.mono
      intro k hk
      obtain ⟨x, hx⟩ := not_forall.mp hk
      by_cases hroot : IsRoot (K k) x
      · exact ⟨x, hroot, le_of_not_gt (fun hlt ↦ hx (fun _ ↦ hlt))⟩
      · exact (hx (fun hr ↦ (hroot hr).elim)).elim
    obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop hFreq
    choose x hRoot hLower using hφbad
    have hUpper (n : ℕ) : x n ≤ R := hBound (φ n) (x n) (hRoot n)
    obtain ⟨ψ, Kb, hψ, hKb, hC, hKbRoots⟩ := hCluster φ hφ
    obtain ⟨y, hy, θ, hθ, hT⟩ := (isCompact_Icc : IsCompact (Icc c R)).tendsto_subseq
      (x := x ∘ ψ) (fun n ↦ ⟨hLower (ψ n), hUpper (ψ n)⟩)
    have hAll := tendsto_eval_of_tendsto_coefficient d (fun n ↦ K (φ (ψ (θ n)))) Kb
      (fun n ↦ x (ψ (θ n))) y (fun n ↦ hK _) hKb (fun i ↦ (hC i).comp hθ.tendsto_atTop) hT
    have hZ : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (Kb.eval y)) := by
      apply hAll.congr
      exact fun n ↦ hRoot (ψ (θ n))
    have hroot : IsRoot Kb y := (tendsto_nhds_unique tendsto_const_nhds hZ).symm
    exact (hcβ.trans_le hy.1).not_ge (hKbRoots y hroot)
  let r := min (α - c) (min re ro)
  have hr : 0 < r := lt_min (sub_pos.mpr hcα) (lt_min hre hro)
  obtain ⟨ne, hne⟩ := eventually_atTop.mp hNe
  obtain ⟨no, hno⟩ := eventually_atTop.mp hNo
  refine ⟨r, hr, ?_⟩
  filter_upwards [hKevent, eventually_ge_atTop (2 * max ne no)] with k hk hN z hz
  have hzr : |z - α| < r := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
  have hcz : c < z := by
    have hLow := (abs_lt.mp hzr).1
    have hr' : r ≤ α - c := min_le_left _ _
    linarith
  refine ⟨?_, fun x hx ↦ (hk x hx).trans hcz⟩
  have hre' : r ≤ re := (min_le_right _ _).trans (min_le_left _ _)
  have hro' : r ≤ ro := (min_le_right _ _).trans (min_le_right _ _)
  let m := k / 2
  have hm : max ne no ≤ m := by dsimp only [m]; omega
  by_cases hmod : k % 2 = 0
  · have hkEq : k = 2 * m := by dsimp only [m]; omega
    rw [hkEq]
    exact hne m ((le_max_left _ _).trans hm) z (Metric.ball_subset_ball hre' hz)
  · have hkEq : k = 2 * m + 1 := by dsimp only [m]; omega
    rw [hkEq]
    exact hno m ((le_max_right _ _).trans hm) z (Metric.ball_subset_ball hro' hz)

end RestartedCG
