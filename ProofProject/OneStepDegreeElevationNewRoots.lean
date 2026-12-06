module

public import ProofProject.OneStepDegreeElevationRootPersistence

@[expose] public section


/-!
# The two new roots created by one-step degree elevation

For monic degree-`r` phase polynomials, the new minus-sheet roots have the
scales

`R - C R^(2-2r)` and `R+1 + C R^(2-2r)`.

This file removes the pole at `R=∞` by homogenising polynomial evaluation
and applies the analytic implicit-function theorem to the corresponding
scaled displacement equations.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

/-- Analytic extension of `epsilon^r * P(epsilon⁻¹+z)` across
`epsilon=0`, written coefficientwise. -/
def oneStepHomogenizedEval (r : ℕ) (P : ℝ[X]) (ez : ℝ × ℝ) : ℝ :=
  ∑ k : Fin (r + 1),
    P.coeff (k : ℕ) * ez.1 ^ (r - (k : ℕ)) *
      (1 + ez.1 * ez.2) ^ (k : ℕ)

theorem oneStepHomogenizedEval_analyticAt
    (r : ℕ) (P : ℝ[X]) (ez : ℝ × ℝ) :
    AnalyticAt ℝ (oneStepHomogenizedEval r P) ez := by
  unfold oneStepHomogenizedEval
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact
    ((analyticAt_const.mul (analyticAt_fst.pow _)).mul
      ((analyticAt_const.add (analyticAt_fst.mul analyticAt_snd)).pow _))

/-- Away from `epsilon=0`, the coefficientwise extension is `epsilon^r * P(epsilon⁻¹+z)`. -/
theorem oneStepHomogenizedEval_eq_scaled_eval
    {r : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ r)
    {epsilon : ℝ} (hepsilon : epsilon ≠ 0) (z : ℝ) :
    oneStepHomogenizedEval r P (epsilon, z) =
      epsilon ^ r * P.eval (epsilon⁻¹ + z) := by
  unfold oneStepHomogenizedEval
  simp only [Prod.fst, Prod.snd]
  change (∑ k : Fin (r + 1),
      (fun n : ℕ => P.coeff n * epsilon ^ (r - n) *
        (1 + epsilon * z) ^ n) k) = _
  rw [show (∑ k : Fin (r + 1),
      (fun n : ℕ => P.coeff n * epsilon ^ (r - n) *
        (1 + epsilon * z) ^ n) k) =
      ∑ k ∈ Finset.range (r + 1),
        P.coeff k * epsilon ^ (r - k) * (1 + epsilon * z) ^ k from
    Fin.sum_univ_eq_sum_range
      (fun n : ℕ => P.coeff n * epsilon ^ (r - n) *
        (1 + epsilon * z) ^ n) (r + 1)]
  rw [Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le hdeg) (epsilon⁻¹ + z)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkr : k ≤ r := by simpa using hk
  rw [show epsilon⁻¹ + z = epsilon⁻¹ * (1 + epsilon * z) by
    field_simp [hepsilon]]
  rw [mul_pow, ← pow_sub_mul_pow epsilon hkr]
  field_simp [hepsilon]
  simp [← mul_pow, hepsilon]

/-- A monic degree-`r` polynomial has homogenized value one at inverse
distance zero. -/
@[simp]
theorem oneStepHomogenizedEval_zero
    {r : ℕ} {P : ℝ[X]} (hP : IsMonicOfDegree P r) (z : ℝ) :
    oneStepHomogenizedEval r P (0, z) = 1 := by
  let top : Fin (r + 1) := ⟨r, by omega⟩
  have hcoeff : P.coeff r = 1 := by
    rw [← hP.natDegree_eq]
    exact hP.monic.coeff_natDegree
  unfold oneStepHomogenizedEval
  rw [Finset.sum_eq_single top]
  · simp [top, hcoeff]
  · intro k _hk hktop
    have hkle : (k : ℕ) ≤ r := by omega
    have hkne : (k : ℕ) ≠ r := by
      intro hk
      apply hktop
      exact Fin.ext hk
    have hklt : (k : ℕ) < r := lt_of_le_of_ne hkle hkne
    simp [zero_pow (Nat.sub_pos_of_lt hklt).ne']
  · intro htop
    exact (htop (Finset.mem_univ top)).elim

/-- The scaled equation for the new root adjacent to `R`.  At
`epsilon=0` it is `-y-sheet*C0`. -/
def oneStepLeftNewRootResidual
    (r : ℕ) (P Q : ℝ[X]) (C0 sheet : ℝ) (ey : ℝ × ℝ) : ℝ :=
  let epsilon := ey.1
  let y := ey.2
  let delta := epsilon ^ (2 * r - 2) * y
  y * (delta - 1) * oneStepHomogenizedEval r P (epsilon, delta) *
      oneStepHomogenizedEval r Q (epsilon, delta) -
    sheet * (1 + epsilon) * C0

/-- The scaled equation for the new root adjacent to `R+1`.  At
`epsilon=0` it is `y-sheet*C0`. -/
def oneStepRightNewRootResidual
    (r : ℕ) (P Q : ℝ[X]) (C0 sheet : ℝ) (ey : ℝ × ℝ) : ℝ :=
  let epsilon := ey.1
  let y := ey.2
  let delta := epsilon ^ (2 * r - 2) * y
  y * (1 + delta) *
      oneStepHomogenizedEval r P (epsilon, 1 + delta) *
      oneStepHomogenizedEval r Q (epsilon, 1 + delta) -
    sheet * (1 + epsilon) * C0

/-- The pole-free left new-root equation is exactly the normalized elevated
sheet equation, multiplied by the harmless factor `1+epsilon`. -/
theorem oneStepLeftNewRootResidual_eq_scaled_sheetResidual
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hPdeg : P.natDegree ≤ r) (hQdeg : Q.natDegree ≤ r)
    (C0 sheet epsilon y : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    oneStepLeftNewRootResidual r P Q C0 sheet (epsilon, y) =
      (1 + epsilon) *
        oneStepNormalizedElevationSheetResidual P Q C0 sheet
          (epsilon, epsilon⁻¹ + epsilon ^ (2 * r - 2) * y) := by
  let delta := epsilon ^ (2 * r - 2) * y
  let t := epsilon⁻¹ + delta
  have hscale : epsilon ^ (2 * r - 2) * epsilon ^ 2 =
      epsilon ^ (2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hphase : epsilon ^ r * epsilon ^ r = epsilon ^ (2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor :
      (1 + epsilon) * (1 - epsilon * t) *
          (1 - epsilon / (1 + epsilon) * t) =
        epsilon ^ (2 * r) * y * (delta - 1) := by
    dsimp [t, delta]
    field_simp [hepsilon, hone]
    rw [← hscale]
    ring
  change y * (delta - 1) * oneStepHomogenizedEval r P (epsilon, delta) *
        oneStepHomogenizedEval r Q (epsilon, delta) -
          sheet * (1 + epsilon) * C0 =
      (1 + epsilon) *
        ((1 - epsilon * t) *
          (1 - epsilon / (1 + epsilon) * t) * P.eval t * Q.eval t -
            sheet * C0)
  rw [oneStepHomogenizedEval_eq_scaled_eval hPdeg hepsilon delta,
    oneStepHomogenizedEval_eq_scaled_eval hQdeg hepsilon delta]
  have ht : epsilon⁻¹ + delta = t := rfl
  rw [ht]
  have hfirst :
      y * (delta - 1) * (epsilon ^ r * P.eval t) *
          (epsilon ^ r * Q.eval t) =
        epsilon ^ (2 * r) * y * (delta - 1) * P.eval t * Q.eval t := by
    calc
      _ = (epsilon ^ r * epsilon ^ r) * y * (delta - 1) *
          P.eval t * Q.eval t := by ring
      _ = _ := by rw [hphase]
  rw [hfirst, ← hfactor]
  ring

/-- The analogous exact identity for the new root adjacent to `R+1`. -/
theorem oneStepRightNewRootResidual_eq_scaled_sheetResidual
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hPdeg : P.natDegree ≤ r) (hQdeg : Q.natDegree ≤ r)
    (C0 sheet epsilon y : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    oneStepRightNewRootResidual r P Q C0 sheet (epsilon, y) =
      (1 + epsilon) *
        oneStepNormalizedElevationSheetResidual P Q C0 sheet
          (epsilon, epsilon⁻¹ + 1 + epsilon ^ (2 * r - 2) * y) := by
  let delta := epsilon ^ (2 * r - 2) * y
  let t := epsilon⁻¹ + 1 + delta
  have hscale : epsilon ^ (2 * r - 2) * epsilon ^ 2 =
      epsilon ^ (2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hphase : epsilon ^ r * epsilon ^ r = epsilon ^ (2 * r) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor :
      (1 + epsilon) * (1 - epsilon * t) *
          (1 - epsilon / (1 + epsilon) * t) =
        epsilon ^ (2 * r) * y * (1 + delta) := by
    dsimp [t, delta]
    field_simp [hepsilon, hone]
    rw [← hscale]
    ring
  change y * (1 + delta) *
        oneStepHomogenizedEval r P (epsilon, 1 + delta) *
        oneStepHomogenizedEval r Q (epsilon, 1 + delta) -
          sheet * (1 + epsilon) * C0 =
      (1 + epsilon) *
        ((1 - epsilon * t) *
          (1 - epsilon / (1 + epsilon) * t) * P.eval t * Q.eval t -
            sheet * C0)
  rw [oneStepHomogenizedEval_eq_scaled_eval hPdeg hepsilon (1 + delta),
    oneStepHomogenizedEval_eq_scaled_eval hQdeg hepsilon (1 + delta)]
  have ht : epsilon⁻¹ + (1 + delta) = t := by
    dsimp [t]
    ring
  rw [ht]
  have hfirst :
      y * (1 + delta) * (epsilon ^ r * P.eval t) *
          (epsilon ^ r * Q.eval t) =
        epsilon ^ (2 * r) * y * (1 + delta) * P.eval t * Q.eval t := by
    calc
      _ = (epsilon ^ r * epsilon ^ r) * y * (1 + delta) *
          P.eval t * Q.eval t := by ring
      _ = _ := by rw [hphase]
  rw [hfirst, ← hfactor]
  ring

theorem oneStepLeftNewRootResidual_zero_iff_sheetResidual_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hPdeg : P.natDegree ≤ r) (hQdeg : Q.natDegree ≤ r)
    (C0 sheet epsilon y : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    oneStepLeftNewRootResidual r P Q C0 sheet (epsilon, y) = 0 ↔
      oneStepNormalizedElevationSheetResidual P Q C0 sheet
        (epsilon, epsilon⁻¹ + epsilon ^ (2 * r - 2) * y) = 0 := by
  rw [oneStepLeftNewRootResidual_eq_scaled_sheetResidual
    hr hPdeg hQdeg C0 sheet epsilon y hepsilon hone]
  simp [hone]

theorem oneStepRightNewRootResidual_zero_iff_sheetResidual_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hPdeg : P.natDegree ≤ r) (hQdeg : Q.natDegree ≤ r)
    (C0 sheet epsilon y : ℝ) (hepsilon : epsilon ≠ 0)
    (hone : 1 + epsilon ≠ 0) :
    oneStepRightNewRootResidual r P Q C0 sheet (epsilon, y) = 0 ↔
      oneStepNormalizedElevationSheetResidual P Q C0 sheet
        (epsilon, epsilon⁻¹ + 1 + epsilon ^ (2 * r - 2) * y) = 0 := by
  rw [oneStepRightNewRootResidual_eq_scaled_sheetResidual
    hr hPdeg hQdeg C0 sheet epsilon y hepsilon hone]
  simp [hone]

theorem oneStepLeftNewRootResidual_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet y : ℝ) :
    oneStepLeftNewRootResidual r P Q C0 sheet (0, y) =
      -y - sheet * C0 := by
  have hexp : 2 * r - 2 ≠ 0 := by omega
  simp [oneStepLeftNewRootResidual, hexp,
    oneStepHomogenizedEval_zero hP,
    oneStepHomogenizedEval_zero hQ]

theorem oneStepRightNewRootResidual_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet y : ℝ) :
    oneStepRightNewRootResidual r P Q C0 sheet (0, y) =
      y - sheet * C0 := by
  have hexp : 2 * r - 2 ≠ 0 := by omega
  simp [oneStepRightNewRootResidual, hexp,
    oneStepHomogenizedEval_zero hP,
    oneStepHomogenizedEval_zero hQ]

theorem oneStepLeftNewRootResidual_analyticAt
    (r : ℕ) (P Q : ℝ[X]) (C0 sheet : ℝ) (ey : ℝ × ℝ) :
    AnalyticAt ℝ (oneStepLeftNewRootResidual r P Q C0 sheet) ey := by
  unfold oneStepLeftNewRootResidual
  have hdelta : AnalyticAt ℝ
      (fun x : ℝ × ℝ => x.1 ^ (2 * r - 2) * x.2) ey :=
    (analyticAt_fst.pow _).mul analyticAt_snd
  have hpair : AnalyticAt ℝ
      (fun x : ℝ × ℝ => (x.1, x.1 ^ (2 * r - 2) * x.2)) ey :=
    analyticAt_fst.prod hdelta
  have hP : AnalyticAt ℝ
      (fun x : ℝ × ℝ => oneStepHomogenizedEval r P
        (x.1, x.1 ^ (2 * r - 2) * x.2)) ey :=
    (oneStepHomogenizedEval_analyticAt r P _).comp hpair
  have hQ : AnalyticAt ℝ
      (fun x : ℝ × ℝ => oneStepHomogenizedEval r Q
        (x.1, x.1 ^ (2 * r - 2) * x.2)) ey :=
    (oneStepHomogenizedEval_analyticAt r Q _).comp hpair
  exact
    (((analyticAt_snd.mul (hdelta.sub analyticAt_const)).mul hP).mul hQ).sub
      ((analyticAt_const.mul (analyticAt_const.add analyticAt_fst)).mul
        analyticAt_const)

theorem oneStepRightNewRootResidual_analyticAt
    (r : ℕ) (P Q : ℝ[X]) (C0 sheet : ℝ) (ey : ℝ × ℝ) :
    AnalyticAt ℝ (oneStepRightNewRootResidual r P Q C0 sheet) ey := by
  unfold oneStepRightNewRootResidual
  have hdelta : AnalyticAt ℝ
      (fun x : ℝ × ℝ => x.1 ^ (2 * r - 2) * x.2) ey :=
    (analyticAt_fst.pow _).mul analyticAt_snd
  have hpair : AnalyticAt ℝ
      (fun x : ℝ × ℝ =>
        (x.1, 1 + x.1 ^ (2 * r - 2) * x.2)) ey :=
    analyticAt_fst.prod (analyticAt_const.add hdelta)
  have hP : AnalyticAt ℝ
      (fun x : ℝ × ℝ => oneStepHomogenizedEval r P
        (x.1, 1 + x.1 ^ (2 * r - 2) * x.2)) ey :=
    (oneStepHomogenizedEval_analyticAt r P _).comp hpair
  have hQ : AnalyticAt ℝ
      (fun x : ℝ × ℝ => oneStepHomogenizedEval r Q
        (x.1, 1 + x.1 ^ (2 * r - 2) * x.2)) ey :=
    (oneStepHomogenizedEval_analyticAt r Q _).comp hpair
  exact
    (((analyticAt_snd.mul (analyticAt_const.add hdelta)).mul hP).mul hQ).sub
      ((analyticAt_const.mul (analyticAt_const.add analyticAt_fst)).mul
        analyticAt_const)

theorem oneStepLeftNewRootResidual_partial_isInvertible
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    (fderiv ℝ (oneStepLeftNewRootResidual r P Q C0 sheet)
        (0, -sheet * C0) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let hf := oneStepLeftNewRootResidual_analyticAt
    r P Q C0 sheet (0, -sheet * C0)
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  have hslice :
      (fun y ↦ oneStepLeftNewRootResidual r P Q C0 sheet (0, y)) =
        fun y ↦ -y - sheet * C0 := by
    funext y
    exact oneStepLeftNewRootResidual_zero hr hP hQ C0 sheet y
  rw [hslice]
  simp

theorem oneStepRightNewRootResidual_partial_isInvertible
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    (fderiv ℝ (oneStepRightNewRootResidual r P Q C0 sheet)
        (0, sheet * C0) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let hf := oneStepRightNewRootResidual_analyticAt
    r P Q C0 sheet (0, sheet * C0)
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  have hslice :
      (fun y ↦ oneStepRightNewRootResidual r P Q C0 sheet (0, y)) =
        fun y ↦ y - sheet * C0 := by
    funext y
    exact oneStepRightNewRootResidual_zero hr hP hQ C0 sheet y
  rw [hslice]
  simp

/-- Scaled displacement of the new root next to `R`. -/
def oneStepLeftNewRootDisplacement
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) : ℝ → ℝ :=
  let hf := oneStepLeftNewRootResidual_analyticAt
    r P Q C0 sheet (0, -sheet * C0)
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (oneStepLeftNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)

/-- Scaled displacement of the new root next to `R+1`. -/
def oneStepRightNewRootDisplacement
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) : ℝ → ℝ :=
  let hf := oneStepRightNewRootResidual_analyticAt
    r P Q C0 sheet (0, sheet * C0)
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (oneStepRightNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)

/-- The actual new root next to the distant incoming phase root
`R=epsilon⁻¹`. -/
def oneStepLeftNewRoot
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) (epsilon : ℝ) : ℝ :=
  epsilon⁻¹ + epsilon ^ (2 * r - 2) *
    oneStepLeftNewRootDisplacement hr hP hQ C0 sheet epsilon

/-- The actual new root next to the distant partner phase root
`R+1=epsilon⁻¹+1`. -/
def oneStepRightNewRoot
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) (epsilon : ℝ) : ℝ :=
  epsilon⁻¹ + 1 + epsilon ^ (2 * r - 2) *
    oneStepRightNewRootDisplacement hr hP hQ C0 sheet epsilon

theorem oneStepLeftNewRootDisplacement_analyticAt
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    AnalyticAt ℝ
      (oneStepLeftNewRootDisplacement hr hP hQ C0 sheet) 0 := by
  let hf := oneStepLeftNewRootResidual_analyticAt
    r P Q C0 sheet (0, -sheet * C0)
  simpa [oneStepLeftNewRootDisplacement, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (oneStepLeftNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)

theorem oneStepRightNewRootDisplacement_analyticAt
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    AnalyticAt ℝ
      (oneStepRightNewRootDisplacement hr hP hQ C0 sheet) 0 := by
  let hf := oneStepRightNewRootResidual_analyticAt
    r P Q C0 sheet (0, sheet * C0)
  simpa [oneStepRightNewRootDisplacement, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (oneStepRightNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)

theorem oneStepLeftNewRootDisplacement_tendsto
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    Tendsto (oneStepLeftNewRootDisplacement hr hP hQ C0 sheet)
      (nhds 0) (nhds (-sheet * C0)) := by
  let hf := oneStepLeftNewRootResidual_analyticAt
    r P Q C0 sheet (0, -sheet * C0)
  simpa [oneStepLeftNewRootDisplacement, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (oneStepLeftNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)

theorem oneStepRightNewRootDisplacement_tendsto
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    Tendsto (oneStepRightNewRootDisplacement hr hP hQ C0 sheet)
      (nhds 0) (nhds (sheet * C0)) := by
  let hf := oneStepRightNewRootResidual_analyticAt
    r P Q C0 sheet (0, sheet * C0)
  simpa [oneStepRightNewRootDisplacement, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (oneStepRightNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)

theorem oneStepLeftNewRoot_offset_tendsto_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    Tendsto (fun epsilon => epsilon ^ (2 * r - 2) *
        oneStepLeftNewRootDisplacement hr hP hQ C0 sheet epsilon)
      (nhds 0) (nhds 0) := by
  have hexp : 2 * r - 2 ≠ 0 := by omega
  have hpow : Tendsto (fun epsilon : ℝ => epsilon ^ (2 * r - 2))
      (nhds 0) (nhds 0) := by
    simpa [hexp] using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (nhds 0) (nhds 0)).pow
        (2 * r - 2))
  simpa using hpow.mul
    (oneStepLeftNewRootDisplacement_tendsto hr hP hQ C0 sheet)

theorem oneStepRightNewRoot_offset_tendsto_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    Tendsto (fun epsilon => epsilon ^ (2 * r - 2) *
        oneStepRightNewRootDisplacement hr hP hQ C0 sheet epsilon)
      (nhds 0) (nhds 0) := by
  have hexp : 2 * r - 2 ≠ 0 := by omega
  have hpow : Tendsto (fun epsilon : ℝ => epsilon ^ (2 * r - 2))
      (nhds 0) (nhds 0) := by
    simpa [hexp] using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (nhds 0) (nhds 0)).pow
        (2 * r - 2))
  simpa using hpow.mul
    (oneStepRightNewRootDisplacement_tendsto hr hP hQ C0 sheet)

theorem oneStepLeftNewRoot_tendsto_atTop
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    Tendsto (oneStepLeftNewRoot hr hP hQ C0 sheet)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hoffset :=
    (oneStepLeftNewRoot_offset_tendsto_zero hr hP hQ C0 sheet).mono_left
      hwithin
  change Tendsto (fun epsilon => epsilon⁻¹ + epsilon ^ (2 * r - 2) *
      oneStepLeftNewRootDisplacement hr hP hQ C0 sheet epsilon)
    (nhdsWithin 0 (Set.Ioi 0)) atTop
  exact tendsto_inv_nhdsGT_zero.atTop_add hoffset

theorem oneStepRightNewRoot_tendsto_atTop
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    Tendsto (oneStepRightNewRoot hr hP hQ C0 sheet)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hoffset :=
    (oneStepRightNewRoot_offset_tendsto_zero hr hP hQ C0 sheet).mono_left
      hwithin
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := tendsto_const_nhds
  change Tendsto (fun epsilon => epsilon⁻¹ + 1 + epsilon ^ (2 * r - 2) *
      oneStepRightNewRootDisplacement hr hP hQ C0 sheet epsilon)
    (nhdsWithin 0 (Set.Ioi 0)) atTop
  convert tendsto_inv_nhdsGT_zero.atTop_add (hone.add hoffset) using 1 <;>
    ring

/-- Every continued bounded old root lies below the new distant pair for
all sufficiently small positive inverse distances. -/
theorem oneStepOldRootFamily_eventually_lt_leftNewRoot
    {n r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) (root : Fin n → ℝ)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0), ∀ i,
      oneStepNormalizedElevationOldRootFamily
          P Q C0 sheet root hsimple epsilon i <
        oneStepLeftNewRoot hr hP hQ C0 sheet epsilon := by
  rw [Filter.eventually_all]
  intro i
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hold :=
    (oneStepNormalizedElevationRootBranch_tendsto
      P Q C0 sheet (root i) (hsimple i)).mono_left hwithin
  have holdBound : ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      oneStepNormalizedElevationOldRootFamily
          P Q C0 sheet root hsimple epsilon i < root i + 1 := by
    simpa [oneStepNormalizedElevationOldRootFamily] using
      hold.eventually_lt_const (by linarith : root i < root i + 1)
  have hnewBound :=
    (oneStepLeftNewRoot_tendsto_atTop hr hP hQ C0 sheet).eventually_gt_atTop
      (root i + 1)
  filter_upwards [holdBound, hnewBound] with epsilon holdBound hnewBound
  exact holdBound.trans hnewBound

/-- On the equality sheet (`sheet=1`) the two new roots lie on the outer
sides of the unit-spaced phase roots, exactly. -/
theorem oneStepMinusNewRoots_eventually_straddle_phase_roots
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    {C0 : ℝ} (hC0 : 0 < C0) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      oneStepLeftNewRoot hr hP hQ C0 1 epsilon < epsilon⁻¹ ∧
        epsilon⁻¹ + 1 < oneStepRightNewRoot hr hP hQ C0 1 epsilon := by
  have hleft : ∀ᶠ epsilon in nhds 0,
      oneStepLeftNewRootDisplacement hr hP hQ C0 1 epsilon < 0 :=
    (oneStepLeftNewRootDisplacement_tendsto hr hP hQ C0 1).eventually_lt_const
      (by simpa using neg_lt_zero.mpr hC0)
  have hright : ∀ᶠ epsilon in nhds 0,
      0 < oneStepRightNewRootDisplacement hr hP hQ C0 1 epsilon :=
    (oneStepRightNewRootDisplacement_tendsto hr hP hQ C0 1).eventually_const_lt
      (by simpa using hC0)
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  filter_upwards [hleft.filter_mono hwithin, hright.filter_mono hwithin,
      self_mem_nhdsWithin] with epsilon hleft hright hepsilon
  have hepsilon_pos : 0 < epsilon := by
    simpa only [Set.mem_Ioi] using hepsilon
  have hpow : 0 < epsilon ^ (2 * r - 2) := pow_pos hepsilon_pos _
  constructor
  · unfold oneStepLeftNewRoot
    have hmul : epsilon ^ (2 * r - 2) *
        oneStepLeftNewRootDisplacement hr hP hQ C0 1 epsilon < 0 :=
      mul_neg_of_pos_of_neg hpow hleft
    linarith
  · unfold oneStepRightNewRoot
    have hmul : 0 < epsilon ^ (2 * r - 2) *
        oneStepRightNewRootDisplacement hr hP hQ C0 1 epsilon :=
      mul_pos hpow hright
    linarith

theorem oneStepLeftNewRootDisplacement_eventually_eq_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    ∀ᶠ epsilon in nhds 0,
      oneStepLeftNewRootResidual r P Q C0 sheet
        (epsilon, oneStepLeftNewRootDisplacement
          hr hP hQ C0 sheet epsilon) = 0 := by
  let hf := oneStepLeftNewRootResidual_analyticAt
    r P Q C0 sheet (0, -sheet * C0)
  have heq := hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
    (oneStepLeftNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)
  have hbase : oneStepLeftNewRootResidual r P Q C0 sheet
      (0, -sheet * C0) = 0 := by
    rw [oneStepLeftNewRootResidual_zero hr hP hQ]
    ring
  rw [hbase] at heq
  simpa [oneStepLeftNewRootDisplacement, hf] using heq

theorem oneStepRightNewRootDisplacement_eventually_eq_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    ∀ᶠ epsilon in nhds 0,
      oneStepRightNewRootResidual r P Q C0 sheet
        (epsilon, oneStepRightNewRootDisplacement
          hr hP hQ C0 sheet epsilon) = 0 := by
  let hf := oneStepRightNewRootResidual_analyticAt
    r P Q C0 sheet (0, sheet * C0)
  have heq := hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
    (oneStepRightNewRootResidual_partial_isInvertible hr hP hQ C0 sheet)
  have hbase : oneStepRightNewRootResidual r P Q C0 sheet
      (0, sheet * C0) = 0 := by
    rw [oneStepRightNewRootResidual_zero hr hP hQ]
    ring
  rw [hbase] at heq
  simpa [oneStepRightNewRootDisplacement, hf] using heq

/-- Simultaneously, every continued old root is a root of the same
normalized elevated sheet polynomial. -/
theorem oneStepNormalizedElevationOldRootFamily_eventually_elevated_eval_eq_zero
    {n : ℕ} {P Q : ℝ[X]} {C0 sheet : ℝ} {root : Fin n → ℝ}
    (hroot : ∀ i, P.eval (root i) * Q.eval (root i) = sheet * C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0), ∀ i,
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C (sheet * C0)).eval
        (oneStepNormalizedElevationOldRootFamily
          P Q C0 sheet root hsimple epsilon i) = 0 := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hsolve :=
    (oneStepNormalizedElevationOldRootFamily_eventually_eq_zero
      hroot hsimple).filter_mono hwithin
  filter_upwards [hsolve, self_mem_nhdsWithin] with epsilon hsolve hepsilon
  have hepsilon_pos : 0 < epsilon := by
    simpa only [Set.mem_Ioi] using hepsilon
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon_pos
  have hR : epsilon⁻¹ ≠ 0 := inv_ne_zero hepsilon0
  have hRone : epsilon⁻¹ + 1 ≠ 0 := by
    have : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon_pos
    linarith
  intro i
  rw [← oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
    hR hRone P Q]
  simpa using hsolve i

/-- For all sufficiently small positive inverse distances, the selected
left branch is a root of the normalized elevated sheet polynomial. -/
theorem oneStepLeftNewRoot_eventually_elevated_eval_eq_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C (sheet * C0)).eval
        (oneStepLeftNewRoot hr hP hQ C0 sheet epsilon) = 0 := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hsolve :=
    (oneStepLeftNewRootDisplacement_eventually_eq_zero
      hr hP hQ C0 sheet).filter_mono hwithin
  filter_upwards [hsolve, self_mem_nhdsWithin] with epsilon hsolve hepsilon
  have hepsilon_pos : 0 < epsilon := by
    simpa only [Set.mem_Ioi] using hepsilon
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon_pos
  have hone : 1 + epsilon ≠ 0 := by linarith
  have hsheet : oneStepNormalizedElevationSheetResidual P Q C0 sheet
      (epsilon, oneStepLeftNewRoot hr hP hQ C0 sheet epsilon) = 0 := by
    exact (oneStepLeftNewRootResidual_zero_iff_sheetResidual_zero
      hr hP.natDegree_eq.le hQ.natDegree_eq.le C0 sheet epsilon
        (oneStepLeftNewRootDisplacement hr hP hQ C0 sheet epsilon)
        hepsilon0 hone).mp hsolve
  have hR : epsilon⁻¹ ≠ 0 := inv_ne_zero hepsilon0
  have hRone : epsilon⁻¹ + 1 ≠ 0 := by
    have : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon_pos
    linarith
  rw [← oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
    hR hRone P Q]
  simpa [oneStepLeftNewRoot] using hsheet

/-- The right branch satisfies the same elevated sheet equation. -/
theorem oneStepRightNewRoot_eventually_elevated_eval_eq_zero
    {r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    (C0 sheet : ℝ) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C (sheet * C0)).eval
        (oneStepRightNewRoot hr hP hQ C0 sheet epsilon) = 0 := by
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have hsolve :=
    (oneStepRightNewRootDisplacement_eventually_eq_zero
      hr hP hQ C0 sheet).filter_mono hwithin
  filter_upwards [hsolve, self_mem_nhdsWithin] with epsilon hsolve hepsilon
  have hepsilon_pos : 0 < epsilon := by
    simpa only [Set.mem_Ioi] using hepsilon
  have hepsilon0 : epsilon ≠ 0 := ne_of_gt hepsilon_pos
  have hone : 1 + epsilon ≠ 0 := by linarith
  have hsheet : oneStepNormalizedElevationSheetResidual P Q C0 sheet
      (epsilon, oneStepRightNewRoot hr hP hQ C0 sheet epsilon) = 0 := by
    exact (oneStepRightNewRootResidual_zero_iff_sheetResidual_zero
      hr hP.natDegree_eq.le hQ.natDegree_eq.le C0 sheet epsilon
        (oneStepRightNewRootDisplacement hr hP hQ C0 sheet epsilon)
        hepsilon0 hone).mp hsolve
  have hR : epsilon⁻¹ ≠ 0 := inv_ne_zero hepsilon0
  have hRone : epsilon⁻¹ + 1 ≠ 0 := by
    have : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon_pos
    linarith
  rw [← oneStepNormalizedElevationSheetResidual_inv_eq_elevated_eval
    hR hRone P Q]
  simpa [oneStepRightNewRoot, add_assoc] using hsheet

/-- The complete root-persistence payload of used before polynomial
factor allocation: all bounded equality roots remain ordered and literal,
the two new equality roots are literal, and the new roots occupy the two
outer sides of the distant unit phase gap. -/
theorem oneStepMinusSheetOldAndNewRoots_eventually
    {n r : ℕ} (hr : 2 ≤ r) {P Q : ℝ[X]}
    (hP : IsMonicOfDegree P r) (hQ : IsMonicOfDegree Q r)
    {C0 : ℝ} (hC0 : 0 < C0) {root : Fin n → ℝ}
    (hroot : ∀ i, P.eval (root i) * Q.eval (root i) = C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ P.eval t * Q.eval t) (root i) ≠ 0)
    (hrootOrder : StrictMono root) :
    ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi 0),
      StrictMono (oneStepNormalizedElevationOldRootFamily
        P Q C0 1 root hsimple epsilon) ∧
      (∀ i,
        (oneStepNormalizedElevatedP epsilon⁻¹ P *
            oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval
          (oneStepNormalizedElevationOldRootFamily
            P Q C0 1 root hsimple epsilon i) = 0) ∧
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval
        (oneStepLeftNewRoot hr hP hQ C0 1 epsilon) = 0 ∧
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval
        (oneStepRightNewRoot hr hP hQ C0 1 epsilon) = 0 ∧
      (∀ i, oneStepNormalizedElevationOldRootFamily
          P Q C0 1 root hsimple epsilon i <
        oneStepLeftNewRoot hr hP hQ C0 1 epsilon) ∧
      oneStepLeftNewRoot hr hP hQ C0 1 epsilon < epsilon⁻¹ ∧
      epsilon⁻¹ + 1 < oneStepRightNewRoot hr hP hQ C0 1 epsilon := by
  have hroot' : ∀ i, P.eval (root i) * Q.eval (root i) = 1 * C0 := by
    simpa using hroot
  have hwithin : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 := inf_le_left
  have horder :=
    (oneStepNormalizedElevationOldRootFamily_eventually_strictMono
      (P := P) (Q := Q) (C0 := C0) (sheet := 1) (root := root)
      hsimple hrootOrder).filter_mono hwithin
  filter_upwards [
      horder,
      oneStepNormalizedElevationOldRootFamily_eventually_elevated_eval_eq_zero
        hroot' hsimple,
      oneStepLeftNewRoot_eventually_elevated_eval_eq_zero
        hr hP hQ C0 1,
      oneStepRightNewRoot_eventually_elevated_eval_eq_zero
        hr hP hQ C0 1,
      oneStepOldRootFamily_eventually_lt_leftNewRoot
        hr hP hQ C0 1 root hsimple,
      oneStepMinusNewRoots_eventually_straddle_phase_roots
        hr hP hQ hC0] with epsilon horder hold hleft hright holdleft hstraddle
  have hold' : ∀ i,
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval
        (oneStepNormalizedElevationOldRootFamily
          P Q C0 1 root hsimple epsilon i) = 0 := by
    simpa only [one_mul] using hold
  have hleft' :
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval
        (oneStepLeftNewRoot hr hP hQ C0 1 epsilon) = 0 := by
    simpa only [one_mul] using hleft
  have hright' :
      (oneStepNormalizedElevatedP epsilon⁻¹ P *
          oneStepNormalizedElevatedQ epsilon⁻¹ Q - C C0).eval
        (oneStepRightNewRoot hr hP hQ C0 1 epsilon) = 0 := by
    simpa only [one_mul] using hright
  exact ⟨horder, hold', hleft', hright', holdleft,
    hstraddle.1, hstraddle.2⟩

end

end ProofProject
