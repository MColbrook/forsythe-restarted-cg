module

public import RestartedCG.SixNodeRootTrackingStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

theorem boundedDegreeRootLimit : BoundedDegreeRootLimit := by
  intro d p q r x hd hq hcoeff hr hzero
  have heval (n : ℕ) := (p n).eval_eq_sum_range' (Nat.lt_succ_of_le (hd n)) (r n)
  have htarget := q.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
  have hf : Tendsto (fun n ↦ (p n).eval (r n)) atTop (𝓝 (q.eval x)) := by
    simp only [heval, htarget]
    exact tendsto_finsetSum _ (fun j _ ↦ (hcoeff j).mul (hr.pow j))
  have hf0 : Tendsto (fun n ↦ (p n).eval (r n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ hn ↦ hn.symm)
  exact tendsto_nhds_unique hf hf0

theorem sixNodeLimitQuadraticRoots : SixNodeLimitQuadraticRoots := by
  intro R e₂ e₃ e₄ e₅ hR h23 h34 h45 hs₂ hs₃ hs₄ hs₅
  obtain ⟨ρ, hρ, hRρ⟩ := (intermediate_value_Icc' h23.le R.continuous.continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (R.eval e₃) (R.eval e₂) from ⟨hs₃, hs₂⟩)
  obtain ⟨σ, hσ, hRσ⟩ := (intermediate_value_Icc h45.le R.continuous.continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (R.eval e₄) (R.eval e₅) from ⟨hs₄, hs₅⟩)
  have hρσ : ρ ≠ σ := ne_of_lt (hρ.2.trans_lt (h34.trans_le hσ.1))
  obtain ⟨A, hA⟩ := (Polynomial.dvd_iff_isRoot.mpr (show R.IsRoot ρ from hRρ))
  have hAσ : A.IsRoot σ := by
    change R.eval σ = 0 at hRσ
    rw [hA, eval_mul, eval_sub, eval_X, eval_C] at hRσ
    exact (mul_eq_zero.mp hRσ).resolve_left (sub_ne_zero.mpr hρσ.symm)
  obtain ⟨B, hB⟩ := Polynomial.dvd_iff_isRoot.mpr hAσ
  have hProd : IsMonicOfDegree ((X - C ρ) * (X - C σ)) 2 := by
    have hρ' : IsMonicOfDegree (X - C ρ) 1 :=
      ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
    have hσ' : IsMonicOfDegree (X - C σ) 1 :=
      ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
    exact hρ'.mul hσ'
  have hFac : R = ((X - C ρ) * (X - C σ)) * B := by
    rw [hA, hB, mul_assoc]
  have hBM : IsMonicOfDegree B 0 := hProd.of_mul_left (by simpa only [← hFac] using hR)
  have hB1 : B = 1 := by
    exact isMonicOfDegree_zero_iff.mp hBM
  exact ⟨ρ, hρ, σ, hσ, by rwa [hB1, mul_one] at hFac⟩

theorem adjacentRootIncrements : AdjacentRootIncrements := by
  intro p r d a b hdeg hb hroot hp
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra! h
  have hf : ∃ᶠ n in atTop, ε ≤ dist (r (n + 1) - r n) 0 :=
    frequently_atTop.mpr h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ, Q, hψ, hQ, hcoeff, hcoeff', huniq⟩ := hp φ hφ
  let seq := fun n ↦ (r (φ (ψ n)), r (φ (ψ n) + 1))
  obtain ⟨xy, hxy, χ, hχ, hxyLim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (s := Set.Icc a b ×ˢ Set.Icc a b) (x := seq) (fun n ↦ ⟨hb _, hb _⟩)
  have hx : Tendsto (fun n ↦ r (φ (ψ (χ n)))) atTop (𝓝 xy.1) :=
    continuous_fst.continuousAt.tendsto.comp hxyLim
  have hy : Tendsto (fun n ↦ r (φ (ψ (χ n)) + 1)) atTop (𝓝 xy.2) :=
    continuous_snd.continuousAt.tendsto.comp hxyLim
  have hQx : Q.IsRoot xy.1 :=
    boundedDegreeRootLimit d _ Q _ xy.1 (fun n ↦ hdeg _) hQ
      (fun j ↦ (hcoeff j).comp hχ.tendsto_atTop) hx (Eventually.of_forall fun n ↦ hroot _)
  have hQy : Q.IsRoot xy.2 :=
    boundedDegreeRootLimit d _ Q _ xy.2 (fun n ↦ hdeg _) hQ
      (fun j ↦ (hcoeff' j).comp hχ.tendsto_atTop) hy (Eventually.of_forall fun n ↦ hroot _)
  have hEq := huniq xy.1 hxy.1 xy.2 hxy.2 hQx hQy
  have hlim : Tendsto (fun n ↦ dist (r (φ (ψ (χ n)) + 1) - r (φ (ψ (χ n)))) 0)
      atTop (𝓝 0) := by
    simpa only [hEq, sub_self, dist_self] using (hy.sub hx).dist
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have hfalse : ε ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n ↦ hbad (ψ (χ n)))
  exact hε.not_ge hfalse

end RestartedCG
