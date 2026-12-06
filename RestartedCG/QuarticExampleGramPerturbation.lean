module

public import RestartedCG.QuarticExampleGramPerturbationStatement
public import RestartedCG.QuarticExampleGramInverse
public import RestartedCG.QuarticExampleRawMoments
public import RestartedCG.QuarticExampleRawDisplacement
public import RestartedCG.QuarticExamplePositivity

@[expose] public section


open scoped BigOperators Classical

namespace ForsytheCG

open ProofProject

theorem prescribedRawGramActionNorm (nodes h : Fin 8 → ℝ)
    (hn : ∀ i, nodes i ∈ Set.Ioo 1 10) (c : Fin 4 → ℝ) :
    ‖(prescribedRawGram nodes h).mulVec c‖ ≤ 88880000 * ‖h‖ * ‖c‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro r
  rw [Real.norm_eq_abs]
  change |∑ s : Fin 4, prescribedRawGram nodes h r s * c s| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s : Fin 4, |prescribedRawGram nodes h r s| * ‖c‖ := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c s)
        (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((prescribedRawMomentBounds nodes hn).2.2.2.2.2.1 h r)
        (norm_nonneg _)

theorem prescribedSignedGramPerturbation : PrescribedSignedGramPerturbation := by
  intro nodes w₀ w hn hw₀ select hselect hgap hsmall
  let Γ₀ := prescribedRawGram nodes w₀
  let Γ := prescribedRawGram nodes w
  let D := supplementDyadic 50
  let R := supplementDyadic (-900000)
  have hD : 0 < D := zpow_pos (by norm_num) _
  have hp : D * (88880000 * R) ≤ 1 / 2 := by
    calc
      _ ≤ D * (supplementDyadic 27 * R) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact mul_le_mul_of_nonneg_right (by norm_num [supplementDyadic])
          (zpow_pos (by norm_num) _).le
      _ = supplementDyadic (-899923) := by
        dsimp only [D, R, supplementDyadic]
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
      _ ≤ supplementDyadic (-1) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num [supplementDyadic]
  have hDmul : 2 * D = supplementDyadic 51 := by
    dsimp only [D, supplementDyadic]
    rw [show (2 : ℝ) ^ (51 : ℤ) = 2 ^ (1 + 50 : ℤ) by rfl,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hdiff : Γ₀ = Γ + prescribedRawGram nodes (w₀ - w) := by
    ext r s
    change prescribedRawGram nodes w₀ r s =
      prescribedRawGram nodes w r s + prescribedRawGram nodes (w₀ - w) r s
    unfold prescribedRawGram finiteMomentGram
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  have ha (c : Fin 4 → ℝ) : ‖c‖ ≤ supplementDyadic 51 * ‖Γ.mulVec c‖ := by
    have hΓ₀ := (prescribedRawGramInverse nodes w₀ hn hw₀ select hselect hgap).1 c
    change ‖c‖ ≤ D * ‖Γ₀.mulVec c‖ at hΓ₀
    rw [hdiff, Matrix.add_mulVec] at hΓ₀
    have hdiffNorm : ‖w₀ - w‖ ≤ R := by
      rw [norm_sub_rev]
      exact hsmall
    have hh : ‖(prescribedRawGram nodes (w₀ - w)).mulVec c‖ ≤ 88880000 * R * ‖c‖ :=
      (prescribedRawGramActionNorm nodes (w₀ - w) hn c).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiffNorm (by norm_num)) (norm_nonneg _))
    have hm := hΓ₀.trans ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hD.le).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hD.le))
    have hk := mul_le_mul_of_nonneg_right hp (norm_nonneg c)
    rw [← hDmul]
    nlinarith only [hm, hk]
  have hinj : Function.Injective Γ.toLin' := by
    intro x y hxy
    have heq : Γ.mulVec (x - y) = 0 := by
      change Γ.toLin' (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hz := ha (x - y)
    simp only [heq, norm_zero, mul_zero, norm_le_zero_iff] at hz
    exact sub_eq_zero.mp hz
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Γ.toLin') rfl).mp hinj
  refine ⟨ha, ?_⟩
  intro b
  obtain ⟨c, hc⟩ := hsurj b
  exact ⟨c, hc, fun d hd ↦ hinj (hd.trans hc.symm)⟩

theorem prescribedRawChartGramInverse : PrescribedRawChartGramInverse := by
  intro d hd q hq nodes hn hboxes a ζ E ha hraw
  let w := prescribedRawWeights d q a ζ E
  let w₀ := prescribedRawWeights d q a 0 0
  let δ := supplementDyadic (-1000000)
  let cast46 (i : Fin 4) : Fin 6 := Fin.castLE (by decide) i
  let select := rawCoreIndex ∘ cast46
  have hw₀ : ∀ i, 0 ≤ w₀ i := by
    let hW := prescribedCoreWeightMargin d hd q hq a ha
    have hbase (i : Fin 6) : 0 < restartFourWeightP d q a i :=
      (zpow_pos (by norm_num) _).trans (hW i)
    intro i
    fin_cases i <;> simp [w₀, prescribedRawWeights, (hbase _).le]
  have hselect (i : Fin 4) : supplementDyadic (-21) ≤ w₀ (select i) := by
    have hW := prescribedCoreWeightMargin d hd q hq a ha
    have hlt : supplementDyadic (-21) < supplementDyadic (-20) :=
      zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    fin_cases i <;>
      simp [w₀, select, cast46, rawCoreIndex, prescribedRawWeights] <;>
      apply hlt.le.trans (hW _).le
  have hgap (i j : Fin 4) (hij : i ≠ j) : 1 < |nodes (select i) - nodes (select j)| := by
    apply prescribedCoreSpectralGaps nodes hboxes
    intro heq
    apply hij
    exact Fin.ext (congrArg (fun t : Fin 6 ↦ t.val) heq)
  have hdiff := (prescribedRawChartDisplacement d q a ζ E hraw).1
  change ‖w - w₀‖ ≤ 4 * δ at hdiff
  have hb : 4 * δ ≤ supplementDyadic (-900000) := by
    calc
      _ = supplementDyadic (-999998) := by
        dsimp only [δ, supplementDyadic]
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact prescribedSignedGramPerturbation nodes w₀ w hn hw₀ select hselect hgap (hdiff.trans hb)

end ForsytheCG