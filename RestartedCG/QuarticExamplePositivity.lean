module

public import RestartedCG.QuarticExamplePositivityStatement
public import ProofProject.RestartFourFixedSheetReturn
public import ProofProject.RestartFourRootBranchConstruction

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

open ProofProject

private theorem positiveDyadic (a : ℤ) : 0 < supplementDyadic a :=
  zpow_pos (by norm_num) a

private theorem increasingDyadic {a b : ℤ} (h : a < b) : supplementDyadic a < supplementDyadic b :=
  zpow_lt_zpow_right₀ (by norm_num) h

private theorem dyadicMultiply (a b : ℤ) :
    supplementDyadic a * supplementDyadic b = supplementDyadic (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm

theorem prescribedCoreAlphaGap
    {d : RestartFourAlgebraicData} (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 6) :
    1 / 4 < |restartFourCoreRoot d q i - d.alpha q| := by
  obtain ⟨_, _, _, _, _, hdata, _⟩ := hd
  have hloc := hdata q hq
  let ξ := restartFourCoreRoot d q i
  have hx : (restartFourFminus q).eval ξ = 0 := by
    rw [hloc.1.2, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (restartFourCoreIndex i))
    simp [ξ, restartFourCoreRoot]
  rw [(restartFourFminus_orderedRootFactorization hq).2, eval_prod] at hx
  simp only [eval_sub, eval_X, eval_C] at hx
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hx
  have heq : ξ = restartFourMinusRootBranch q j := sub_eq_zero.mp hj
  have hbox := (restartFourMinusRootBranch_spec hq j).1
  have halpha := hloc.2.2.2.1
  change 1 / 4 < |ξ - d.alpha q|
  rw [heq, lt_abs]
  have hsep :
      restartFourMinusRootUpper j < (2952193 / 10000000 : ℝ) - 1 / 4 ∨
      (29521955 / 100000000 : ℝ) + 1 / 4 < restartFourMinusRootLower j := by
    fin_cases j <;> norm_num [restartFourMinusRootUpper, restartFourMinusRootLower]
  rcases hsep with hlo | hhi
  · right
    linarith only [hbox.2, hlo, halpha.1]
  · left
    linarith only [hbox.1, hhi, halpha.2]

theorem prescribedCoreWeightMargin : PrescribedCoreWeightMargin := by
  intro d hd q hq a ha i
  let ξ := restartFourCoreRoot d q i
  let α := d.alpha q
  have hgap : 1 / 4 < |ξ - α| := prescribedCoreAlphaGap hd hq i
  have hξ : ξ - α ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hgap
    norm_num at hgap
  have htiny : supplementDyadic (-24) < 1 / 8 := by norm_num [supplementDyadic]
  have hratio : (a - α) / (ξ - α) < 1 / 2 := by
    apply (le_abs_self _).trans_lt
    rw [abs_div]
    exact (div_lt_iff₀ ((by norm_num : (0 : ℝ) < 1 / 4).trans hgap)).mpr
      (by linarith only [ha.trans_lt htiny, hgap])
  have hrel : ξ - a = (1 - (a - α) / (ξ - α)) * (ξ - α) := by
    field_simp [hξ]
    ring
  have hfac : restartFourWeightP d q a i =
      (1 - (a - α) / (ξ - α)) * restartFourWeightP d q α i := by
    unfold restartFourWeightP
    change (ξ - a) * _ / _ = (1 - (a - α) / (ξ - α)) * ((ξ - α) * _ / _)
    rw [hrel]
    ring
  obtain ⟨_, _, _, _, _, hdata, _⟩ := hd
  obtain ⟨_, _, _, _, _, _, _, hw, _⟩ := hdata q hq
  have hwα : 1 / (2 : ℝ) ^ 19 < restartFourWeightP d q α i := (hw i).1
  have hwpos : 0 < restartFourWeightP d q α i := (by norm_num : (0 : ℝ) < 1 / 2 ^ 19).trans hwα
  rw [hfac]
  calc
    _ = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 19) := by norm_num [supplementDyadic]
    _ < (1 / 2 : ℝ) * restartFourWeightP d q α i := mul_lt_mul_of_pos_left hwα (by norm_num)
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hratio]) hwpos

set_option maxHeartbeats 1000000 in
theorem prescribedRawWeightPositivity : PrescribedRawWeightPositivity := by
  intro d hd q hq a ζ E ha hζ hE
  let δ := supplementDyadic (-1000000)
  have hδ : 0 < δ := positiveDyadic _
  have hsmall : 6 * δ < supplementDyadic (-20) := by
    calc
      _ < supplementDyadic 3 * δ :=
        mul_lt_mul_of_pos_right (by norm_num [supplementDyadic]) hδ
      _ = supplementDyadic (-999997) := by
        dsimp only [δ]
        rw [dyadicMultiply]
        norm_num
      _ < _ := increasingDyadic (by norm_num)
  have hcore := prescribedCoreWeightMargin d hd q hq a ha
  have hζlo (i : Fin 4) : -δ ≤ ζ i := (abs_le.mp (hζ i)).1
  have hζhi (i : Fin 4) : ζ i ≤ δ := (abs_le.mp (hζ i)).2
  obtain ⟨_, _, _, _, _, hdata, _⟩ := hd
  have hInj : Function.Injective (restartFourCoreRoot d q) := by
    have hIdx' : ∀ i j : Fin 6, restartFourCoreIndex i = restartFourCoreIndex j → i = j := by
      decide
    have hIdx : Function.Injective restartFourCoreIndex := fun _ _ ↦ hIdx' _ _
    exact (hdata q hq).1.1.injective.comp hIdx
  have hmass := restartFourWeightP_sum_eq_one (a := a) hInj
  constructor
  · intro i
    fin_cases i
    · change 0 < restartFourWeightP d q a 0
      exact (positiveDyadic (-20)).trans (hcore 0)
    · change 0 < restartFourWeightP d q a 1 + ζ 0
      linarith only [hcore 1, hζlo 0, hδ, hsmall]
    · change 0 < restartFourWeightP d q a 2 + ζ 1
      linarith only [hcore 2, hζlo 1, hδ, hsmall]
    · change 0 < restartFourWeightP d q a 3 + ζ 2
      linarith only [hcore 3, hζlo 2, hδ, hsmall]
    · change 0 < restartFourWeightP d q a 4 + ζ 3
      linarith only [hcore 4, hζlo 3, hδ, hsmall]
    · change 0 < restartFourWeightP d q a 5 - ζ 0 - ζ 1 - ζ 2 - ζ 3 - E 0 - E 1
      linarith only [hcore 5, hζhi 0, hζhi 1, hζhi 2, hζhi 3, (hE 0).2, (hE 1).2, hsmall]
    · exact (hE 0).1
    · exact (hE 1).1
  · simp [Fin.sum_univ_succ] at hmass
    simp [prescribedRawWeights, Fin.sum_univ_succ]
    linarith only [hmass]

theorem prescribedScaledWeightPositivity : PrescribedScaledWeightPositivity := by
  intro d hd q hq a t v₀ V Ehat ha ht htt hv₀ hc hV hE
  let B := supplementDyadic 500001
  let μ := supplementDyadic (-20)
  have hμ₁ : μ < 1 := by
    change supplementDyadic (-20) < _
    rw [← show supplementDyadic 0 = 1 from zpow_zero _]
    exact increasingDyadic (by norm_num)
  have hB₁ : 1 < B := by
    change 1 < supplementDyadic 500001
    rw [← show supplementDyadic 0 = 1 from zpow_zero _]
    exact increasingDyadic (by norm_num)
  have hBdouble : B + B = supplementDyadic 500002 := by
    rw [← two_mul, ← show supplementDyadic 1 = 2 from zpow_one _]
    dsimp only [B]
    rw [dyadicMultiply]
    norm_num
  have hVbound (i : Fin 4) : |V i| ≤ supplementDyadic 500002 := by
    calc
      |V i| = |(V i - v₀ i) + v₀ i| := by rw [sub_add_cancel]
      _ ≤ |V i - v₀ i| + |v₀ i| := abs_add_le _ _
      _ ≤ B + B := add_le_add ((hV i).trans hB₁.le) (hv₀ i)
      _ = _ := hBdouble
  have hEbound (g : Fin 2) : |Ehat g| ≤ supplementDyadic 500002 := by
    calc
      |Ehat g| = |(Ehat g - d.amplitude q g) + d.amplitude q g| := by rw [sub_add_cancel]
      _ ≤ |Ehat g - d.amplitude q g| + |d.amplitude q g| := abs_add_le _ _
      _ ≤ B + B := add_le_add ((hE g).trans (hμ₁.trans hB₁).le) (hc g)
      _ = _ := hBdouble
  have hd' := hd
  obtain ⟨_, _, _, _, _, hdata, _⟩ := hd'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcm, hcp, _⟩ := hdata q hq
  have hsmall₀ : μ < 1 / (2 : ℝ) ^ 15 := by norm_num [μ, supplementDyadic]
  have hsmall₁ : μ < 1 / 4 := by norm_num [μ, supplementDyadic]
  have hElo₀ : -μ ≤ Ehat 0 - d.amplitude q 0 := (abs_le.mp (hE 0)).1
  have hElo₁ : -μ ≤ Ehat 1 - d.amplitude q 1 := (abs_le.mp (hE 1)).1
  have hEpos₀ : 0 < Ehat 0 := by linarith only [hElo₀, hcm, hsmall₀]
  have hEpos₁ : 0 < Ehat 1 := by linarith only [hElo₁, hcp, hsmall₁]
  have hEpos (g : Fin 2) : 0 < Ehat g := by
    fin_cases g
    · exact hEpos₀
    · exact hEpos₁
  apply prescribedRawWeightPositivity d hd q hq a _ _ ha
  · intro i
    rw [abs_mul, abs_of_pos ht]
    calc
      _ ≤ supplementDyadic (-2000000) * supplementDyadic 500002 :=
        mul_le_mul htt (hVbound i) (abs_nonneg _) (positiveDyadic _).le
      _ = supplementDyadic (-1499998) := by rw [dyadicMultiply]; norm_num
      _ ≤ _ := (increasingDyadic (by norm_num)).le
  · intro g
    refine ⟨mul_pos (pow_pos ht _) (hEpos g), ?_⟩
    calc
      _ ≤ supplementDyadic (-2000000) ^ 2 * supplementDyadic 500002 :=
        mul_le_mul (pow_le_pow_left₀ ht.le htt _) ((le_abs_self _).trans (hEbound g))
          (hEpos g).le (sq_nonneg _)
      _ = supplementDyadic (-3499998) := by rw [pow_two, dyadicMultiply, dyadicMultiply]; norm_num
      _ ≤ _ := (increasingDyadic (by norm_num)).le

end ForsytheCG