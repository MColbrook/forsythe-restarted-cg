module

public import RestartedCG.QuarticExampleFourierOperatorBoundStatement
public import RestartedCG.SupplementDyadic

@[expose] public section


namespace ForsytheCG

theorem prescribedFourierOperatorBound : PrescribedFourierOperatorBound := by
  intro A J hA hJ hAupper hJupper
  let p := supplementDyadic 18100000
  let q := supplementDyadic 21200000
  have hdPos (k : ℤ) : 0 < supplementDyadic k := zpow_pos (by norm_num) _
  have hdMono : Monotone supplementDyadic := fun _ _ h ↦
    zpow_le_zpow_right₀ (by norm_num) h
  have hdOne (k : ℤ) (hk : 0 ≤ k) : 1 ≤ supplementDyadic k := by
    simpa only [supplementDyadic, zpow_zero] using hdMono hk
  have hmul (i j : ℤ) : supplementDyadic i * supplementDyadic j = supplementDyadic (i + j) :=
    (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) i j).symm
  have hTwo : supplementDyadic 1 = 2 := zpow_one _
  have h100 : (100 : ℝ) ≤ supplementDyadic 7 := by norm_num [supplementDyadic]
  have hA₂ : 1 + A ≤ supplementDyadic 30001 := by
    calc
      _ ≤ supplementDyadic 30000 + supplementDyadic 30000 := add_le_add (hdOne _ (by norm_num)) hAupper
      _ = supplementDyadic 1 * supplementDyadic 30000 := by rw [hTwo, two_mul]
      _ = _ := hmul 1 30000
  have hDOne : 1 ≤ supplementDyadic 3000010 * (1 + q) := by
    calc
      _ = (1 : ℝ) * 1 := by norm_num
      _ ≤ _ := mul_le_mul (hdOne _ (by norm_num)) (by linarith only [hdPos 21200000]) zero_le_one (hdPos _).le
  have hJ₂ : 1 + J ≤ supplementDyadic 1 * (supplementDyadic 3000010 * (1 + q)) := by
    rw [hTwo, two_mul]
    exact add_le_add hDOne hJupper
  have hPsum := supplementHopfInverseScalars
  dsimp only [SupplementHopfInverseScalars] at hPsum
  change 100 * (1 + A) * p ^ 2 * (1 + J) < _
  calc
    _ ≤ supplementDyadic 7 * supplementDyadic 30001 * p ^ 2 *
        (supplementDyadic 1 * (supplementDyadic 3000010 * (1 + q))) := by
      have hbase : 100 * (1 + A) ≤ supplementDyadic 7 * supplementDyadic 30001 :=
        mul_le_mul h100 hA₂ (by linarith) (hdPos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right hbase (sq_nonneg p)) hJ₂ (by linarith)
        (mul_nonneg (mul_nonneg (hdPos _).le (hdPos _).le) (sq_nonneg p))
    _ = p ^ 2 * supplementDyadic 3000000 * (1 + q) * supplementDyadic 30019 := by
      have hsplit : supplementDyadic 3000010 = supplementDyadic 3000000 * supplementDyadic 10 := by
        rw [hmul]
        exact congrArg supplementDyadic (by norm_num : (3000010 : ℤ) = 3000000 + 10)
      rw [hsplit]
      calc
        _ = p ^ 2 * supplementDyadic 3000000 * (1 + q) *
            (supplementDyadic 7 * supplementDyadic 30001 * supplementDyadic 1 * supplementDyadic 10) := by ring
        _ = _ := by simp only [hmul]; congr 1 <;> norm_num
    _ ≤ p ^ 2 * supplementDyadic 3000000 * (1 + q) * supplementDyadic 400000 :=
      mul_le_mul_of_nonneg_left (hdMono (by norm_num))
        (mul_nonneg (mul_nonneg (sq_nonneg p) (hdPos _).le) (by linarith only [show 0 < q from hdPos _]))
    _ < supplementDyadic 60800001 := hPsum.1
    _ < _ := hPsum.2

end ForsytheCG

#print axioms ForsytheCG.prescribedFourierOperatorBound
