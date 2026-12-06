module

public import ProofProject.SixNodeQuadraticGcdAllocationBranches

@[expose] public section


/-!
# Analytic allocation through a linear-gcd collision

At a proper linear-gcd fixed pair the fixed-sheet sextic has one double
root and four further simple roots.  The Morse coordinate splits the double
root as `q` and `-q`; the simple roots continue through the level `q²`.
Allocating one split root to each cubic gives a coprime fixed-sheet pair for
every sufficiently small nonzero parameter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped Topology

set_option maxHeartbeats 4000000

def sixNodeLinearGcdLeft (root : Fin 6 → ℝ) : Polynomial ℝ :=
  (X - C (root 0)) * (X - C (root 2)) * (X - C (root 3))

def sixNodeLinearGcdRight (root : Fin 6 → ℝ) : Polynomial ℝ :=
  (X - C (root 1)) * (X - C (root 4)) * (X - C (root 5))

theorem sixNodeLinearGcdLeft_isMonicOfDegree (root : Fin 6 → ℝ) :
    (sixNodeLinearGcdLeft root).IsMonicOfDegree 3 := by
  simp only [sixNodeLinearGcdLeft]
  simpa using ((isMonicOfDegree_X_sub_one (root 0)).mul
    (isMonicOfDegree_X_sub_one (root 2))).mul
      (isMonicOfDegree_X_sub_one (root 3))

theorem sixNodeLinearGcdRight_isMonicOfDegree (root : Fin 6 → ℝ) :
    (sixNodeLinearGcdRight root).IsMonicOfDegree 3 := by
  simp only [sixNodeLinearGcdRight]
  simpa using ((isMonicOfDegree_X_sub_one (root 1)).mul
    (isMonicOfDegree_X_sub_one (root 4))).mul
      (isMonicOfDegree_X_sub_one (root 5))

theorem sixNodeLinearGcd_mul_eq_prod (root : Fin 6 → ℝ) :
    sixNodeLinearGcdLeft root * sixNodeLinearGcdRight root =
      ∏ i : Fin 6, (X - C (root i)) := by
  simp [sixNodeLinearGcdLeft, sixNodeLinearGcdRight,
    Fin.prod_univ_succ]
  ring

theorem sixNodeLinearGcd_coprime_of_injective
    {root : Fin 6 → ℝ} (hinj : Function.Injective root) :
    IsCoprime (sixNodeLinearGcdLeft root)
      (sixNodeLinearGcdRight root) := by
  have hpair (i j : Fin 6) (hij : i ≠ j) :
      IsCoprime (X - C (root i)) (X - C (root j)) :=
    isCoprime_X_sub_C_X_sub_C_of_ne (hinj.ne hij)
  simp only [sixNodeLinearGcdLeft, sixNodeLinearGcdRight]
  have h0 : IsCoprime (X - C (root 0))
      ((X - C (root 1)) * (X - C (root 4)) *
        (X - C (root 5))) :=
    ((hpair 0 1 (by decide)).mul_right
      (hpair 0 4 (by decide))).mul_right (hpair 0 5 (by decide))
  have h2 : IsCoprime (X - C (root 2))
      ((X - C (root 1)) * (X - C (root 4)) *
        (X - C (root 5))) :=
    ((hpair 2 1 (by decide)).mul_right
      (hpair 2 4 (by decide))).mul_right (hpair 2 5 (by decide))
  have h3 : IsCoprime (X - C (root 3))
      ((X - C (root 1)) * (X - C (root 4)) *
        (X - C (root 5))) :=
    ((hpair 3 1 (by decide)).mul_right
      (hpair 3 4 (by decide))).mul_right (hpair 3 5 (by decide))
  exact (h0.mul_left h2).mul_left h3

structure SixNodeLinearGcdSplitRootData
    (D : Polynomial ℝ) (C₀ r a₀ a₁ b₀ b₁ : ℝ) where
  root : ℝ → Fin 6 → ℝ
  root_analyticAt : ∀ i, AnalyticAt ℝ (fun q ↦ root q i) 0
  root_zero : root 0 = ![r, r, a₀, a₁, b₀, b₁]
  eventually_injective_of_ne :
    ∀ᶠ q in nhds 0, q ≠ 0 → Function.Injective (root q)
  eventually_fixedProduct :
    ∀ᶠ q in nhds 0,
      D + C (C₀ - q ^ 2) = ∏ i : Fin 6, (X - C (root q i))

namespace SixNodeLinearGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r a₀ a₁ b₀ b₁ : ℝ}

@[simp]
theorem left_zero
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁) :
    sixNodeLinearGcdLeft (d.root 0) =
      (X - C r) * (X - C a₀) * (X - C a₁) := by
  rw [d.root_zero]
  rfl

@[simp]
theorem right_zero
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁) :
    sixNodeLinearGcdRight (d.root 0) =
      (X - C r) * (X - C b₀) * (X - C b₁) := by
  rw [d.root_zero]
  rfl

theorem left_eval_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (x : ℝ) :
    AnalyticAt ℝ (fun q ↦ (sixNodeLinearGcdLeft (d.root q)).eval x) 0 := by
  simp only [sixNodeLinearGcdLeft, eval_mul, eval_sub, eval_X, eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 0)).mul
    (analyticAt_const.sub (d.root_analyticAt 2))).mul
      (analyticAt_const.sub (d.root_analyticAt 3)))

theorem right_eval_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (x : ℝ) :
    AnalyticAt ℝ (fun q ↦ (sixNodeLinearGcdRight (d.root q)).eval x) 0 := by
  simp only [sixNodeLinearGcdRight, eval_mul, eval_sub, eval_X, eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 1)).mul
    (analyticAt_const.sub (d.root_analyticAt 4))).mul
      (analyticAt_const.sub (d.root_analyticAt 5)))

theorem eventually_allocations_fixedProduct
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁) :
    ∀ᶠ q in nhds 0,
      sixNodeLinearGcdLeft (d.root q) *
          sixNodeLinearGcdRight (d.root q) =
        D + C (C₀ - q ^ 2) := by
  filter_upwards [d.eventually_fixedProduct] with q hq
  exact (sixNodeLinearGcd_mul_eq_prod (d.root q)).trans hq.symm

theorem eventually_allocations_coprime_of_ne
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁) :
    ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeLinearGcdLeft (d.root q))
        (sixNodeLinearGcdRight (d.root q)) := by
  filter_upwards [d.eventually_injective_of_ne] with q hq hq0
  exact sixNodeLinearGcd_coprime_of_injective (hq hq0)

end SixNodeLinearGcdSplitRootData

/-- One double root and four simple roots give the analytic punctured
coprime allocation required for the linear-gcd continuation. -/
theorem exists_sixNodeLinearGcdSplitRootData
    {D : Polynomial ℝ} {C₀ r a₀ a₁ b₀ b₁ : ℝ}
    (hD : D.IsMonicOfDegree 6)
    (hbaseFactor : D + C C₀ =
      (X - C r) ^ 2 * ((X - C a₀) * (X - C a₁)) *
        ((X - C b₀) * (X - C b₁)))
    (hDr : D.eval r = -C₀)
    (hDa₀ : D.eval a₀ = -C₀) (hDa₁ : D.eval a₁ = -C₀)
    (hDb₀ : D.eval b₀ = -C₀) (hDb₁ : D.eval b₁ = -C₀)
    (hra₀ : r ≠ a₀) (hra₁ : r ≠ a₁)
    (hrb₀ : r ≠ b₀) (hrb₁ : r ≠ b₁)
    (ha₀a₁ : a₀ ≠ a₁) (ha₀b₀ : a₀ ≠ b₀)
    (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀)
    (ha₁b₁ : a₁ ≠ b₁) (hb₀b₁ : b₀ ≠ b₁)
    {s : ℝ → ℝ}
    (hsA : AnalyticAt ℝ s r) (hszero : s r = 0)
    (hsderiv : deriv s r ≠ 0)
    (hssq : ∀ᶠ t in nhds r, D.eval t - D.eval r = s t ^ 2)
    (hDdera₀ : D.derivative.eval a₀ ≠ 0)
    (hDdera₁ : D.derivative.eval a₁ ≠ 0)
    (hDderb₀ : D.derivative.eval b₀ ≠ 0)
    (hDderb₁ : D.derivative.eval b₁ ≠ 0) :
    Nonempty (SixNodeLinearGcdSplitRootData
      D C₀ r a₀ a₁ b₀ b₁) := by
  obtain ⟨rp, hrpA, hrp0, hrpT, hrpRight⟩ :=
    exists_analyticLocalInverse_zeroBranch hsA hszero hsderiv
  let phiA₀ : ℝ → ℝ := fun t ↦ D.eval t - D.eval a₀
  let phiA₁ : ℝ → ℝ := fun t ↦ D.eval t - D.eval a₁
  let phiB₀ : ℝ → ℝ := fun t ↦ D.eval t - D.eval b₀
  let phiB₁ : ℝ → ℝ := fun t ↦ D.eval t - D.eval b₁
  have hphiA₀A : AnalyticAt ℝ phiA₀ a₀ :=
    (AnalyticOnNhd.eval_polynomial D a₀ (Set.mem_univ a₀)).sub analyticAt_const
  have hphiA₁A : AnalyticAt ℝ phiA₁ a₁ :=
    (AnalyticOnNhd.eval_polynomial D a₁ (Set.mem_univ a₁)).sub analyticAt_const
  have hphiB₀A : AnalyticAt ℝ phiB₀ b₀ :=
    (AnalyticOnNhd.eval_polynomial D b₀ (Set.mem_univ b₀)).sub analyticAt_const
  have hphiB₁A : AnalyticAt ℝ phiB₁ b₁ :=
    (AnalyticOnNhd.eval_polynomial D b₁ (Set.mem_univ b₁)).sub analyticAt_const
  have hphiA₀zero : phiA₀ a₀ = 0 := by simp [phiA₀]
  have hphiA₁zero : phiA₁ a₁ = 0 := by simp [phiA₁]
  have hphiB₀zero : phiB₀ b₀ = 0 := by simp [phiB₀]
  have hphiB₁zero : phiB₁ b₁ = 0 := by simp [phiB₁]
  have hphiA₀deriv : deriv phiA₀ a₀ ≠ 0 := by
    rw [((D.hasDerivAt a₀).sub_const (D.eval a₀)).deriv]
    exact hDdera₀
  have hphiA₁deriv : deriv phiA₁ a₁ ≠ 0 := by
    rw [((D.hasDerivAt a₁).sub_const (D.eval a₁)).deriv]
    exact hDdera₁
  have hphiB₀deriv : deriv phiB₀ b₀ ≠ 0 := by
    rw [((D.hasDerivAt b₀).sub_const (D.eval b₀)).deriv]
    exact hDderb₀
  have hphiB₁deriv : deriv phiB₁ b₁ ≠ 0 := by
    rw [((D.hasDerivAt b₁).sub_const (D.eval b₁)).deriv]
    exact hDderb₁
  obtain ⟨a₀Inv, ha₀A, ha₀zero, ha₀T, ha₀Right⟩ :=
    exists_analyticLocalInverse_zeroBranch hphiA₀A hphiA₀zero hphiA₀deriv
  obtain ⟨a₁Inv, ha₁A, ha₁zero, ha₁T, ha₁Right⟩ :=
    exists_analyticLocalInverse_zeroBranch hphiA₁A hphiA₁zero hphiA₁deriv
  obtain ⟨b₀Inv, hb₀A, hb₀zero, hb₀T, hb₀Right⟩ :=
    exists_analyticLocalInverse_zeroBranch hphiB₀A hphiB₀zero hphiB₀deriv
  obtain ⟨b₁Inv, hb₁A, hb₁zero, hb₁T, hb₁Right⟩ :=
    exists_analyticLocalInverse_zeroBranch hphiB₁A hphiB₁zero hphiB₁deriv
  let rm : ℝ → ℝ := fun q ↦ rp (-q)
  let a₀r : ℝ → ℝ := fun q ↦ a₀Inv (q ^ 2)
  let a₁r : ℝ → ℝ := fun q ↦ a₁Inv (q ^ 2)
  let b₀r : ℝ → ℝ := fun q ↦ b₀Inv (q ^ 2)
  let b₁r : ℝ → ℝ := fun q ↦ b₁Inv (q ^ 2)
  let root : ℝ → Fin 6 → ℝ :=
    fun q ↦ ![rp q, rm q, a₀r q, a₁r q, b₀r q, b₁r q]
  have hnegA : AnalyticAt ℝ (fun q : ℝ ↦ -q) 0 := analyticAt_id.neg
  have hsqA : AnalyticAt ℝ (fun q : ℝ ↦ q ^ 2) 0 := analyticAt_id.pow 2
  have hrmA : AnalyticAt ℝ rm 0 := hrpA.comp_of_eq hnegA (by norm_num)
  have ha₀rA : AnalyticAt ℝ a₀r 0 := ha₀A.comp_of_eq hsqA (by norm_num)
  have ha₁rA : AnalyticAt ℝ a₁r 0 := ha₁A.comp_of_eq hsqA (by norm_num)
  have hb₀rA : AnalyticAt ℝ b₀r 0 := hb₀A.comp_of_eq hsqA (by norm_num)
  have hb₁rA : AnalyticAt ℝ b₁r 0 := hb₁A.comp_of_eq hsqA (by norm_num)
  have hrm0 : rm 0 = r := by simp [rm, hrp0]
  have ha₀r0 : a₀r 0 = a₀ := by simp [a₀r, ha₀zero]
  have ha₁r0 : a₁r 0 = a₁ := by simp [a₁r, ha₁zero]
  have hb₀r0 : b₀r 0 = b₀ := by simp [b₀r, hb₀zero]
  have hb₁r0 : b₁r 0 = b₁ := by simp [b₁r, hb₁zero]
  have hrmT : Tendsto rm (nhds 0) (nhds r) := by
    simpa only [hrm0] using hrmA.continuousAt.tendsto
  have ha₀rT : Tendsto a₀r (nhds 0) (nhds a₀) := by
    simpa only [ha₀r0] using ha₀rA.continuousAt.tendsto
  have ha₁rT : Tendsto a₁r (nhds 0) (nhds a₁) := by
    simpa only [ha₁r0] using ha₁rA.continuousAt.tendsto
  have hb₀rT : Tendsto b₀r (nhds 0) (nhds b₀) := by
    simpa only [hb₀r0] using hb₀rA.continuousAt.tendsto
  have hb₁rT : Tendsto b₁r (nhds 0) (nhds b₁) := by
    simpa only [hb₁r0] using hb₁rA.continuousAt.tendsto
  have hnegT : Tendsto (fun q : ℝ ↦ -q) (nhds 0) (nhds 0) := by
    simpa using hnegA.continuousAt.tendsto
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    simpa using hsqA.continuousAt.tendsto
  have hrmRight : ∀ᶠ q in nhds 0, s (rm q) = -q := by
    simpa only [rm] using hnegT.eventually hrpRight
  have ha₀rRight : ∀ᶠ q in nhds 0, phiA₀ (a₀r q) = q ^ 2 := by
    simpa only [a₀r] using hsqT.eventually ha₀Right
  have ha₁rRight : ∀ᶠ q in nhds 0, phiA₁ (a₁r q) = q ^ 2 := by
    simpa only [a₁r] using hsqT.eventually ha₁Right
  have hb₀rRight : ∀ᶠ q in nhds 0, phiB₀ (b₀r q) = q ^ 2 := by
    simpa only [b₀r] using hsqT.eventually hb₀Right
  have hb₁rRight : ∀ᶠ q in nhds 0, phiB₁ (b₁r q) = q ^ 2 := by
    simpa only [b₁r] using hsqT.eventually hb₁Right
  have hrpSq := hrpT.eventually hssq
  have hrmSq := hrmT.eventually hssq
  have hrootEvals : ∀ᶠ q in nhds 0,
      ∀ i : Fin 6, (D + C (C₀ - q ^ 2)).eval (root q i) = 0 := by
    filter_upwards [hrpRight, hrmRight, ha₀rRight, ha₁rRight,
      hb₀rRight, hb₁rRight, hrpSq, hrmSq] with
      q hp hm ha0 ha1 hb0 hb1 hps hms
    intro i
    fin_cases i
    · simp [root]
      have he : D.eval (rp q) = D.eval r + s (rp q) ^ 2 := by linarith
      rw [he, hDr, hp]
      ring
    · simp [root]
      have he : D.eval (rm q) = D.eval r + s (rm q) ^ 2 := by linarith
      rw [he, hDr, hm]
      ring
    · simp [root]
      dsimp only [phiA₀] at ha0
      linarith
    · simp [root]
      dsimp only [phiA₁] at ha1
      linarith
    · simp [root]
      dsimp only [phiB₀] at hb0
      linarith
    · simp [root]
      dsimp only [phiB₁] at hb1
      linarith
  have h01 : ∀ᶠ q in nhds 0, q ≠ 0 → rp q ≠ rm q := by
    filter_upwards [hrpRight, hrmRight] with q hp hm hq heq
    have he := congrArg s heq
    rw [hp, hm] at he
    exact hq (by linarith)
  have h02 := eventually_ne_of_tendsto_nhds_ne hrpT ha₀rT hra₀
  have h03 := eventually_ne_of_tendsto_nhds_ne hrpT ha₁rT hra₁
  have h04 := eventually_ne_of_tendsto_nhds_ne hrpT hb₀rT hrb₀
  have h05 := eventually_ne_of_tendsto_nhds_ne hrpT hb₁rT hrb₁
  have h12 := eventually_ne_of_tendsto_nhds_ne hrmT ha₀rT hra₀
  have h13 := eventually_ne_of_tendsto_nhds_ne hrmT ha₁rT hra₁
  have h14 := eventually_ne_of_tendsto_nhds_ne hrmT hb₀rT hrb₀
  have h15 := eventually_ne_of_tendsto_nhds_ne hrmT hb₁rT hrb₁
  have h23 := eventually_ne_of_tendsto_nhds_ne ha₀rT ha₁rT ha₀a₁
  have h24 := eventually_ne_of_tendsto_nhds_ne ha₀rT hb₀rT ha₀b₀
  have h25 := eventually_ne_of_tendsto_nhds_ne ha₀rT hb₁rT ha₀b₁
  have h34 := eventually_ne_of_tendsto_nhds_ne ha₁rT hb₀rT ha₁b₀
  have h35 := eventually_ne_of_tendsto_nhds_ne ha₁rT hb₁rT ha₁b₁
  have h45 := eventually_ne_of_tendsto_nhds_ne hb₀rT hb₁rT hb₀b₁
  have hinjective : ∀ᶠ q in nhds 0,
      q ≠ 0 → Function.Injective (root q) := by
    filter_upwards [h01, h02, h03, h04, h05, h12, h13, h14, h15,
      h23, h24, h25, h34, h35, h45] with
      q h01q h02q h03q h04q h05q h12q h13q h14q h15q
        h23q h24q h25q h34q h35q h45q
    intro hq i j hij
    fin_cases i <;> fin_cases j <;> simp_all [root]
  have hfixedProduct : ∀ᶠ q in nhds 0,
      D + C (C₀ - q ^ 2) = ∏ i : Fin 6, (X - C (root q i)) := by
    filter_upwards [hrootEvals, hinjective] with q heval hinj
    by_cases hq : q = 0
    · subst q
      calc
        D + C (C₀ - 0 ^ 2) = D + C C₀ := by norm_num
        _ = (X - C r) ^ 2 * ((X - C a₀) * (X - C a₁)) *
            ((X - C b₀) * (X - C b₁)) := hbaseFactor
        _ = ∏ i : Fin 6, (X - C (root 0 i)) := by
          simp [root, rm, a₀r, a₁r, b₀r, b₁r, hrp0,
            ha₀zero, ha₁zero, hb₀zero, hb₁zero,
            Fin.prod_univ_succ]
          ring
    · have hconst : (C (C₀ - q ^ 2)).natDegree < 6 := by
        rw [natDegree_C]
        norm_num
      exact monicSextic_eq_prod_X_sub_C_of_injective_roots
        (hD.add_right hconst) (root q) (hinj hq) (heval)
  refine ⟨⟨root, ?_, ?_, hinjective, hfixedProduct⟩⟩
  · intro i
    fin_cases i
    · exact hrpA
    · exact hrmA
    · exact ha₀rA
    · exact ha₁rA
    · exact hb₀rA
    · exact hb₁rA
  · funext i
    fin_cases i <;>
      simp [root, rm, a₀r, a₁r, b₀r, b₁r, hrp0,
        ha₀zero, ha₁zero, hb₀zero, hb₁zero]

end

end ProofProject
