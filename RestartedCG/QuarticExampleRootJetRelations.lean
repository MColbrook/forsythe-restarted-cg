module

public import RestartedCG.QuarticExampleRootJetRelationsStatement
public import RestartedCG.QuarticExampleRootSlope

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

private theorem derivative_eq_zero_on {f : ℝ → ℝ} {v q : ℝ}
    (hf : ∀ t ∈ restartFourQInterval, f t = 0)
    (hq : q ∈ restartFourQInterval) (hd : HasDerivAt f v q) : v = 0 := by
  have hzero : HasDerivWithinAt f 0 restartFourQInterval q :=
    (hasDerivWithinAt_const q restartFourQInterval (0 : ℝ)).congr_of_mem hf hq
  have hu : UniqueDiffOn ℝ restartFourQInterval := by
    unfold restartFourQInterval
    exact uniqueDiffOn_Icc (by norm_num)
  rw [← hd.deriv]
  exact hzero.deriv_eq_zero (hu q hq)

private theorem implicitHigherRelations (x : ℝ → ℝ)
    (hAnalytic : AnalyticOnNhd ℝ x restartFourQInterval)
    (hfirst : ∀ q ∈ restartFourQInterval,
      rootJetEquation1 (fun k ↦ rootXDerivativeCoefficient k q (x q))
        (fun k ↦ rootQDerivativeCoefficient k (x q)) (fun k ↦ rootJet x k q) = 0) :
    ∀ q ∈ restartFourQInterval,
      let a := fun k ↦ rootXDerivativeCoefficient k q (x q)
      let b := fun k ↦ rootQDerivativeCoefficient k (x q)
      let v := fun k ↦ rootJet x k q
      rootJetEquation2 a b v = 0 ∧ rootJetEquation3 a b v = 0 ∧
      rootJetEquation4 a b v = 0 ∧ rootJetEquation5 a b v = 0 := by
  let a (k : ℕ) (q : ℝ) := rootXDerivativeCoefficient k q (x q)
  let b (k : ℕ) (q : ℝ) := rootQDerivativeCoefficient k (x q)
  let v (k : ℕ) := rootJet x k
  have hvSucc (k : ℕ) : v (k + 1) = deriv (v k) := by
    funext t
    change ((deriv^[k + 1]) x) t = deriv ((deriv^[k]) x) t
    rw [Function.iterate_succ_apply']
  have hAnalyticV (k : ℕ) (q : ℝ) (hq : q ∈ restartFourQInterval) :
      AnalyticAt ℝ (v k) q := by
    induction k with
    | zero => exact hAnalytic q hq
    | succ k ih =>
      rw [hvSucc]
      exact ih.deriv
  have hV (k : ℕ) (q : ℝ) (hq : q ∈ restartFourQInterval) :
      HasDerivAt (v k) (v (k + 1) q) q := by
    rw [hvSucc]
    exact (hAnalyticV k q hq).differentiableAt.hasDerivAt
  have hB (k : ℕ) (q : ℝ) (hq : q ∈ restartFourQInterval) :
      HasDerivAt (b k) (b (k + 1) q * v 1 q) q := by
    let R := (Polynomial.derivative^[k]) restartFourR
    have hx : HasDerivAt x (v 1 q) q := hV 0 q hq
    have h := (R.hasDerivAt (x q)).comp q hx
    convert h using 1 <;> first | rfl | simp only [b, R, rootQDerivativeCoefficient, Function.iterate_succ_apply']
  have hA (k : ℕ) (q : ℝ) (hq : q ∈ restartFourQInterval) :
      HasDerivAt (a k) (a (k + 1) q * v 1 q - b (k + 1) q) q := by
    have hx : HasDerivAt x (v 1 q) q := hV 0 q hq
    have hd := ((hB (k + 1) q hq).mul (hx.sub (hasDerivAt_id q))).add
      ((hasDerivAt_const q ((k + 1 : ℕ) : ℝ)).mul (hB k q hq))
    convert hd using 1
    all_goals
      first
      | rfl
      | (funext t; rfl)
      | (simp only [a, b, rootXDerivativeCoefficient, Nat.cast_add, Nat.cast_one, Pi.sub_apply, id_eq]; ring)
  have hE1 : ∀ q ∈ restartFourQInterval,
      rootJetEquation1 (fun k ↦ a k q) (fun k ↦ b k q) (fun k ↦ v k q) = 0 := hfirst
  have hE2 : ∀ q ∈ restartFourQInterval,
      rootJetEquation2 (fun k ↦ a k q) (fun k ↦ b k q) (fun k ↦ v k q) = 0 := by
    intro q hq
    apply derivative_eq_zero_on hE1 hq
    have hd := (((hA 0 q hq).mul
        (hV 1 q hq)).sub
      (hB 0 q hq))
    convert hd using 1 <;> first | rfl | (simp [rootJetEquation1, rootJetEquation2] <;> ring)
  have hE3 : ∀ q ∈ restartFourQInterval,
      rootJetEquation3 (fun k ↦ a k q) (fun k ↦ b k q) (fun k ↦ v k q) = 0 := by
    intro q hq
    apply derivative_eq_zero_on hE2 hq
    have hd := ((((hA 0 q hq).mul
          (hV 2 q hq)).add
        ((hA 1 q hq).mul
          ((hV 1 q hq).pow 2))).sub
      (((hasDerivAt_const q (2 : ℝ)).mul
          (hB 1 q hq)).mul
        (hV 1 q hq)))
    convert hd using 1 <;> first | rfl | (simp [rootJetEquation2, rootJetEquation3] <;> ring)
  have hE4 : ∀ q ∈ restartFourQInterval,
      rootJetEquation4 (fun k ↦ a k q) (fun k ↦ b k q) (fun k ↦ v k q) = 0 := by
    intro q hq
    apply derivative_eq_zero_on hE3 hq
    have hd := (((((hA 0 q hq).mul
            (hV 3 q hq)).add
          ((hA 2 q hq).mul
            ((hV 1 q hq).pow 3))).add
        ((((hasDerivAt_const q (3 : ℝ)).mul
              (hA 1 q hq)).mul
            (hV 1 q hq)).mul
          (hV 2 q hq))).sub
      ((hasDerivAt_const q (3 : ℝ)).mul
        (((hB 2 q hq).mul
            ((hV 1 q hq).pow 2)).add
          ((hB 1 q hq).mul
            (hV 2 q hq)))))
    convert hd using 1 <;> first | rfl | (simp [rootJetEquation3, rootJetEquation4] <;> ring)
  have hE5 : ∀ q ∈ restartFourQInterval,
      rootJetEquation5 (fun k ↦ a k q) (fun k ↦ b k q) (fun k ↦ v k q) = 0 := by
    intro q hq
    apply derivative_eq_zero_on hE4 hq
    have hd := (((((((hA 0 q hq).mul
                (hV 4 q hq)).add
              ((hA 3 q hq).mul
                ((hV 1 q hq).pow 4))).add
            ((((hasDerivAt_const q (6 : ℝ)).mul
                  (hA 2 q hq)).mul
                ((hV 1 q hq).pow 2)).mul
              (hV 2 q hq))).add
          (((hasDerivAt_const q (3 : ℝ)).mul
              (hA 1 q hq)).mul
            ((hV 2 q hq).pow 2))).add
        ((((hasDerivAt_const q (4 : ℝ)).mul
              (hA 1 q hq)).mul
            (hV 1 q hq)).mul
          (hV 3 q hq))).sub
      ((hasDerivAt_const q (4 : ℝ)).mul
        ((((hB 3 q hq).mul
              ((hV 1 q hq).pow 3)).add
            ((((hasDerivAt_const q (3 : ℝ)).mul
                  (hB 2 q hq)).mul
                (hV 1 q hq)).mul
              (hV 2 q hq))).add
          ((hB 1 q hq).mul
            (hV 3 q hq)))))
    convert hd using 1 <;> first | rfl | (simp [rootJetEquation4, rootJetEquation5] <;> ring)
  exact fun q hq ↦ ⟨hE2 q hq, hE3 q hq, hE4 q hq, hE5 q hq⟩

theorem prescribedRootHigherDerivativeEquations : PrescribedRootHigherDerivativeEquations := by
  intro q hq i x hx
  have H (f : ℝ → ℝ[X]) (c : ℝ)
      (hf : ∀ t, f t = restartFourR * (X - C t) + C c)
      (hs : AnalyticOnNhd ℝ x restartFourQInterval)
      (hD : ∀ t ∈ restartFourQInterval,
        supplementDyadic (-14) < |(f t).derivative.eval (x t)|)
      (hEq : ∀ t ∈ restartFourQInterval,
        deriv x t = restartFourR.eval (x t) / (f t).derivative.eval (x t)) :
      ∀ t ∈ restartFourQInterval,
        rootJetEquation1 (fun k ↦ rootXDerivativeCoefficient k t (x t))
          (fun k ↦ rootQDerivativeCoefficient k (x t)) (fun k ↦ rootJet x k t) = 0 := by
    intro t ht
    have hcoef : rootXDerivativeCoefficient 0 t (x t) = (f t).derivative.eval (x t) := by
      rw [hf]
      simp [rootXDerivativeCoefficient, rootQDerivativeCoefficient, derivative_mul, derivative_sub]
    have hn : (f t).derivative.eval (x t) ≠ 0 :=
      abs_pos.mp ((zpow_pos (by norm_num) _).trans (hD t ht))
    simp only [rootJetEquation1, hcoef, rootJet, Function.iterate_one, hEq t ht,
      rootQDerivativeCoefficient, Function.iterate_zero_apply]
    field_simp [hn] <;> ring
  rcases hx with rfl | rfl
  · apply implicitHigherRelations _ (restartFourMinusRootBranch_analyticOnNhd i) _ q hq
    exact H restartFourFminus (-restartFourC)
      (fun t ↦ by simp [restartFourFminus, restartFourR, restartFourQbar, restartFourQ, sub_eq_add_neg]; ring)
      (restartFourMinusRootBranch_analyticOnNhd i)
      (fun t ht ↦ (prescribedRootDerivativeDenominator t ht i).1)
      (fun t ht ↦ (prescribedRootFirstDerivative t ht i).1)
  · apply implicitHigherRelations _ (restartFourPlusRootBranch_analyticOnNhd i) _ q hq
    exact H restartFourFplus restartFourC
      (fun t ↦ by simp [restartFourFplus, restartFourR, restartFourQbar, restartFourQ]; ring)
      (restartFourPlusRootBranch_analyticOnNhd i)
      (fun t ht ↦ (prescribedRootDerivativeDenominator t ht i).2)
      (fun t ht ↦ (prescribedRootFirstDerivative t ht i).2.1)

end ForsytheCG