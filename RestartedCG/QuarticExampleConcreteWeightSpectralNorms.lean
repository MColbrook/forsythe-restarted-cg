module

public import RestartedCG.QuarticExampleConcreteWeightSpectralNormsStatement
public import RestartedCG.QuarticExampleActualTangentBounds
public import RestartedCG.QuarticExampleActualScalarRateBounds
public import RestartedCG.QuarticExampleWeightNormalLiftBounds

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 800000 in
theorem prescribedConcreteWeightSpectralNorms : PrescribedConcreteWeightSpectralNorms := by
  intro hb
  dsimp only
  intro hd q hq
  let d := restartFourBranchSelectedData hb
  let a := d.alpha q
  let nStar : Fin 4 → ℝ := ![0, restartFourCriticalB d q 0,
    restartFourCriticalB d q 1, restartFourCriticalB d q 2]
  have hK (n : Fin 4 → ℝ) (B : ℝ) (hB : 0 ≤ B) (hn : ∀ j, |n j| ≤ B) (i : Fin 4) :
      |prescribedKwt d q a n i| ≤ (2 : ℝ) ^ 54 * B ∧
      |deriv (fun b ↦ prescribedKwt d q b n i) a| ≤ (2 : ℝ) ^ 70 * B := by
    let p (b : ℝ) := prescribedIncomingLift d q b (n 0) (n 2) (n 3) (n 1)
    obtain ⟨hVal, k, hDeriv, hBound⟩ := prescribedWeightNormalLiftBounds
      (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
      restartFourDirectTangentVector d.qStar d.omegaStar hd q hq p
      (n 0) (n 2) (n 3) (n 1) B hB (hn 0) (hn 2) (hn 3) (hn 1)
      (fun b ↦ prescribedIncomingLift_degree d q b (n 0) (n 2) (n 3) (n 1))
      (fun b j ↦ prescribedIncomingLift_apply d q b (n 0) (n 2) (n 3) (n 1) j) i
    exact ⟨hVal, by
      change |deriv (fun b ↦ prescribedWeightNormalLift d q b (p b) (n 1) i) a| ≤ _
      change HasDerivAt (fun b ↦ prescribedWeightNormalLift d q b (p b) (n 1) i) k a at hDeriv
      rw [hDeriv.deriv]
      exact hBound⟩
  obtain ⟨_, hCentre, _⟩ := prescribedActualTangentBounds hb hd q hq
  have hnStar (j : Fin 4) : |nStar j| ≤ (2 : ℝ) ^ 44 := by
    fin_cases j
    · norm_num [nStar]
    · exact hCentre 0
    · exact hCentre 1
    · exact hCentre 2
  obtain ⟨hMass, _⟩ := prescribedActualScalarRateBounds hb q hq
  refine ⟨hK, ?_, ?_⟩
  · intro i
    change |prescribedKwt d q a nStar i| + |d.amplitude q 0| + |d.amplitude q 1| < _
    rw [abs_of_pos (hMass 0).1, abs_of_pos (hMass 1).1]
    have hh := (hK nStar ((2 : ℝ) ^ 44) (by positivity) hnStar i).1
    calc
      _ ≤ (2 : ℝ) ^ 100 := by linarith only [hh, (hMass 0).2, (hMass 1).2]
      _ < _ := pow_lt_pow_right₀ (by norm_num) (by decide)
  · intro L hL₀ hL hLe
    have hNorm : ‖L‖ ≤ (2 : ℝ) ^ 118 := by
      apply L.opNorm_le_bound (by positivity)
      intro x
      let B := ‖x‖
      let U := (2 : ℝ) ^ 115 * B
      have hX (i : Fin 7) : |x i| ≤ B := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hSmall : B ≤ U := by
        apply le_mul_of_one_le_left (norm_nonneg _)
        norm_num
      have hMiddle (j : Fin 4) : |L x (j.succ.castAdd 2)| ≤ U := by
        rw [hL]
        let n : Fin 4 → ℝ := fun i ↦ x (i.succ.castAdd 2)
        have hn (i : Fin 4) : |n i| ≤ B := hX _
        have hK₀ := (hK n B (norm_nonneg _) hn j).1
        have hK₁ := (hK nStar ((2 : ℝ) ^ 44) (by positivity) hnStar j).2
        change |prescribedKwt d q a n j + x 0 * deriv (fun b ↦ prescribedKwt d q b nStar j) a| ≤ _
        calc
          _ ≤ |prescribedKwt d q a n j| + |x 0 * deriv (fun b ↦ prescribedKwt d q b nStar j) a| :=
            abs_add_le _ _
          _ ≤ (2 : ℝ) ^ 54 * B + B * ((2 : ℝ) ^ 70 * ((2 : ℝ) ^ 44)) := by
            rw [abs_mul]
            exact add_le_add hK₀ (mul_le_mul (hX 0) hK₁ (abs_nonneg _) (norm_nonneg _))
          _ ≤ U := by dsimp [U]; linarith only [norm_nonneg x]
      have hOutput (i : Fin 7) : |L x i| ≤ U := by
        fin_cases i
        · change |L x 0| ≤ _
          rw [hL₀]
          exact (hX 0).trans hSmall
        · exact hMiddle 0
        · exact hMiddle 1
        · exact hMiddle 2
        · exact hMiddle 3
        · change |L x (Fin.natAdd 5 (0 : Fin 2))| ≤ _
          rw [hLe]
          exact (hX _).trans hSmall
        · change |L x (Fin.natAdd 5 (1 : Fin 2))| ≤ _
          rw [hLe]
          exact (hX _).trans hSmall
      have hSquare : (∑ i : Fin 7, ‖L x i‖ ^ 2) ≤ (8 * U) ^ 2 := by
        calc
          _ ≤ ∑ _i : Fin 7, U ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hOutput i) _
          _ ≤ _ := by norm_num [Finset.sum_const]; nlinarith only [sq_nonneg U]
      calc
        _ = Real.sqrt (∑ i : Fin 7, ‖L x i‖ ^ 2) := PiLp.norm_eq_of_L2 _
        _ ≤ Real.sqrt ((8 * U) ^ 2) := Real.sqrt_le_sqrt hSquare
        _ = 8 * U := Real.sqrt_sq (by dsimp [U, B]; positivity)
        _ = _ := by dsimp [U, B]; ring
    exact hNorm.trans_lt (pow_lt_pow_right₀ (by norm_num) (by decide))

end ForsytheCG

#print axioms ForsytheCG.prescribedConcreteWeightSpectralNorms
