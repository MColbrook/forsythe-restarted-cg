module

public import RestartedCG.QuarticExampleConjugatedReturnStatement
public import RestartedCG.QuarticExampleAffineJets
public import RestartedCG.QuarticExampleRawChartRegularity
public import RestartedCG.QuarticExampleLocalComposition

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

private theorem factorialBound (k : ℕ) (hk : k ≤ 5) : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
  apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
  norm_num [supplementDyadic, Nat.factorial]

set_option maxHeartbeats 1000000 in
theorem prescribedConjugatedReturnSharpJet : PrescribedConjugatedReturnSharpJet := by
  intro α c v qStar omega d hd q hq z ζ E ha hδ
  let x := (q, z)
  let f := prescribedJointChartInv d
  let r := prescribedJointRawReturn
  let g := prescribedJointChart d
  let y := f x
  let p := r y
  have hdata := (show IsRestartFourAlgebraicHopfCertificate d from hd).2.2.2.2.2.1 q hq
  have hAlpha : α q ∈ restartFourAlphaInterval := hdata.2.2.2.1
  unfold restartFourAlphaInterval at hAlpha
  have hz0 : |z 0| ≤ 64 := by
    have halpha : |α q| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hAlpha.1], by linarith [hAlpha.2]⟩
    have h := abs_add_le (z 0 - α q) (α q)
    rw [sub_add_cancel] at h
    refine h.trans ((add_le_add ha halpha).trans ?_)
    norm_num [supplementDyadic]
  have hδ₁ : supplementDyadic (-1000000) ≤ 1 := by
    change (2 : ℝ) ^ (-1000000 : ℤ) ≤ 1
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hδnorm : ‖ζ‖ + |E 0| + |E 1| ≤ 1 := hδ.trans hδ₁
  have hζ : ‖ζ‖ ≤ 64 := by linarith only [hδnorm, abs_nonneg (E 0), abs_nonneg (E 1)]
  have hE₀ : |E 0| ≤ 64 := by linarith only [hδnorm, norm_nonneg ζ, abs_nonneg (E 1)]
  have hE₁ : |E 1| ≤ 64 := by linarith only [hδnorm, norm_nonneg ζ, abs_nonneg (E 0)]
  have hz : ‖z‖ ≤ 64 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hζ' (j : Fin 4) : |ζ j| ≤ 64 := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm ζ j).trans hζ
    fin_cases i
    · exact hz0
    · exact hζ' 0
    · exact hζ' 1
    · exact hζ' 2
    · exact hζ' 3
    · exact hE₀
    · exact hE₁
  obtain ⟨hf, hfB⟩ := prescribedAffineReconstructionJet α c v qStar omega q hq z hz
  obtain ⟨_, hOut, hr, hrB⟩ := prescribedRawChartSharpRegularity α c v qStar omega hd q hq
    (z 0) ζ E ha hδ
  obtain ⟨hg, hgB⟩ := prescribedAffineCoordinateJet α c v qStar omega q hq p.2 hOut
  have hf' : ContDiffAt ℝ 5 f x := hf
  have hr' : ContDiffAt ℝ 5 r (f x) := hr
  have hg' : ContDiffAt ℝ 5 g ((r ∘ f) x) := hg
  have hrf : ContDiffAt ℝ 5 (r ∘ f) x := hr'.comp x hf'
  have hfrB (k : ℕ) (hk : k ≤ 5) :
      ‖iteratedFDeriv ℝ k (r ∘ f) x‖ ≤ supplementDyadic (40535 + 125574 * (k : ℤ)) := by
    let A := supplementDyadic (40528 + 120562 * (k : ℤ))
    let B := supplementDyadic 5012
    have hB : 1 ≤ B := by
      change (1 : ℝ) ≤ (2 : ℝ) ^ (5012 : ℤ)
      rw [← zpow_zero (2 : ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hA (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j r (f x)‖ ≤ A :=
      (hrB j (hj.trans hk)).le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hi (j : ℕ) (hj : j ≤ k) (hj₀ : 1 ≤ j) : ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j :=
      (hfB j (hj.trans hk)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hj₀)
    apply (prescribedLocalCompositionBound f r x 5 k hk hf' hr' A B hA hi).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (factorialBound k hk)
      (zpow_pos (by norm_num) _).le) (pow_nonneg (zero_le_one.trans hB) _)).trans
    dsimp only [A, B, supplementDyadic]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨hg'.comp x hrf, fun k hk ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k (g ∘ (r ∘ f)) x‖ < _
  let C := supplementDyadic (5013 + 10512 * (k : ℤ))
  let D := supplementDyadic 166109
  have hC (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j g ((r ∘ f) x)‖ ≤ C :=
    (hgB j (hj.trans hk)).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hD (j : ℕ) (hj : j ≤ k) (hj₀ : 1 ≤ j) : ‖iteratedFDeriv ℝ j (r ∘ f) x‖ ≤ D ^ j := by
    apply (hfrB j (hj.trans hk)).trans
    dsimp only [D, supplementDyadic]
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  apply (prescribedLocalCompositionBound (r ∘ f) g x 5 k hk hrf hg' C D hC hD).trans_lt
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (factorialBound k hk)
    (zpow_pos (by norm_num) _).le) (pow_nonneg (zpow_pos (by norm_num) _).le _)).trans_lt
  dsimp only [C, D, supplementDyadic]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

theorem prescribedConjugatedReturnDerivativeBounds : PrescribedConjugatedReturnDerivativeBounds := by
  intro α c v qStar omega d hd q hq z ζ E ha hδ
  obtain ⟨hs, hb⟩ := prescribedConjugatedReturnSharpJet α c v qStar omega hd q hq z ha hδ
  refine ⟨hs, fun k hk ↦ (hb k hk).trans_le ?_⟩
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG