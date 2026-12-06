module

public import RestartedCG.QuarticExampleFirstTimeJetsStatement
public import RestartedCG.QuarticExampleLiteralScaling
public import RestartedCG.QuarticExampleLiteralCoreJet
public import RestartedCG.QuarticExampleQuadraticPathJet
public import RestartedCG.QuarticExampleTimeCoefficient

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 500000 in
theorem prescribedFirstTimeJets : PrescribedFirstTimeJets := by
  intro α c v qStar omega d hd q hq z ha hz x b V E F A B
  have hbase : b = (q, prescribedRawSheet (z 0)) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  let vec : Fin 4 → ℝ := ![z 1, z 2, z 3, z 4]
  have hvec : V = prescribedCoreDirection vec := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  have harg (t : ℝ) : (q, prescribedWeightScale t z) = b + t • V + t ^ 2 • E := by
    apply Prod.ext
    · change q = q + t * 0 + t ^ 2 * 0
      ring
    · funext i
      fin_cases i <;>
        simp [b, V, E, x, prescribedChartBase, prescribedWeightOneDirections,
          prescribedWeightTwoDirections, prescribedChartMask, prescribedChartCoordinate,
          prescribedWeightScale, Prod.mk_add_mk, Prod.smul_mk, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
  have hdiff : ContDiffAt ℝ 2 F b := by
    rw [hbase]
    apply ((prescribedConjugatedReturnSharpJet α c v qStar omega hd q hq
      (prescribedRawSheet (z 0)) ha ?_).1).of_le (by norm_num)
    have hZero : (![0,0,0,0] : Fin 4 → ℝ) = 0 := by funext i; fin_cases i <;> rfl
    change ‖(![0,0,0,0] : Fin 4 → ℝ)‖ + |(0 : ℝ)| + |(0 : ℝ)| ≤ _
    rw [hZero, norm_zero, abs_zero, add_zero, add_zero]
    exact (zpow_pos (by norm_num) _).le
  have hJ := prescribedQuadraticPathJet (ℝ × (Fin 7 → ℝ)) (ℝ × (Fin 7 → ℝ))
    F b V E hdiff
  have hC (k : ℕ) (hk : k ≤ 5) := prescribedPhysicalTimeCoefficient
    α c v qStar omega hd q hq z ha hz k hk
  have hPath : (fun t : ℝ ↦ prescribedConjugatedReturn d (q, prescribedWeightScale t z)) =
      F ∘ (fun t ↦ b + t • V + t ^ 2 • E) := by
    funext t
    exact congrArg F (harg t)
  have hFirst : prescribedTimeTaylorCoefficient d 1 x = A V := by
    rw [hC 1 (by decide), hPath, iteratedDeriv_one, hJ.1]
    simp [A]
  refine ⟨?_, hFirst, ?_, ?_⟩
  · rw [hC 0 (by decide), hPath]
    simp only [iteratedDeriv_zero, Function.comp_apply, zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rw [hbase]
    exact (prescribedLiteralSheetNeutrality α c v qStar omega hd q hq (z 0) ha).1
  · rw [hC 2 (by decide), hPath, hJ.2]
    change (Nat.factorial 2 : ℝ)⁻¹ • (B V V + (2 : ℝ) • A E) = _
    norm_num [smul_add, smul_smul]
  · intro i
    rw [hFirst]
    change ((fderiv ℝ F b) V).2 (prescribedCoreNormalChartIndex i) = _
    rw [hbase, hvec]
    have h := prescribedLiteralCoreFirstJet α c v qStar omega hd q hq (z 0) ha vec i
    rw [h]
    fin_cases i <;> rfl

end ForsytheCG
