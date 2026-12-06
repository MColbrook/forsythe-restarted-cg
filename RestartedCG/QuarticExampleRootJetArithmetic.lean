module

public import RestartedCG.QuarticExampleRootJetArithmeticStatement

@[expose] public section


namespace ForsytheCG

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem prescribedRootJetArithmetic : PrescribedRootJetArithmetic := by
  intro u₁ u₂ u₃ u₄ u₅ hu₁ hu₂ hu₃ hu₄ h₁ hr₂ hr₃ hr₄ hr₅
  let U₁ := supplementDyadic 58
  let U₂ := supplementDyadic 175
  let U₃ := supplementDyadic 294
  let U₄ := supplementDyadic 420
  have hU₁ : 0 ≤ U₁ := (zpow_pos (by norm_num) _).le
  have hU₂ : 0 ≤ U₂ := (zpow_pos (by norm_num) _).le
  have hU₃ : 0 ≤ U₃ := (zpow_pos (by norm_num) _).le
  have hU₄ : 0 ≤ U₄ := (zpow_pos (by norm_num) _).le
  have hsplit₃ : U₃ = supplementDyadic 147 * supplementDyadic 147 := by
    exact zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (147 : ℤ) 147
  have hsplit₄ : U₄ = supplementDyadic 210 * supplementDyadic 210 := by
    exact zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (210 : ℤ) 210
  have hsplit₅ : supplementDyadic 550 = supplementDyadic 200 * (supplementDyadic 175 * supplementDyadic 175) := by
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  have h₂ : u₂ < U₂ := hr₂.trans_lt (by
    calc
      _ ≤ U₁ * rootJetPositiveMajorant2 U₁ := by
        unfold rootJetPositiveMajorant2
        gcongr
      _ < _ := by norm_num [U₁, U₂, supplementDyadic, rootJetPositiveMajorant2])
  have h₃ : u₃ < U₃ := hr₃.trans_lt (by
    calc
      _ ≤ U₁ * rootJetPositiveMajorant3 U₁ U₂ := by
        unfold rootJetPositiveMajorant3
        gcongr <;> exact h₂.le
      _ < _ := by norm_num [U₁, U₂, hsplit₃, supplementDyadic, rootJetPositiveMajorant3])
  have h₄ : u₄ < U₄ := hr₄.trans_lt (by
    calc
      _ ≤ U₁ * rootJetPositiveMajorant4 U₁ U₂ U₃ := by
        unfold rootJetPositiveMajorant4
        gcongr <;> first | exact h₂.le | exact h₃.le
      _ < _ := by norm_num [U₁, U₂, hsplit₃, hsplit₄, supplementDyadic, rootJetPositiveMajorant4])
  have h₅ : u₅ < supplementDyadic 550 := hr₅.trans_lt (by
    calc
      _ ≤ U₁ * rootJetPositiveMajorant5 U₁ U₂ U₃ U₄ := by
        unfold rootJetPositiveMajorant5
        gcongr <;> first | exact h₂.le | exact h₃.le | exact h₄.le
      _ < _ := by
        rw [hsplit₅]
        norm_num [U₁, U₂, hsplit₃, hsplit₄, supplementDyadic, rootJetPositiveMajorant5])
  exact ⟨h₂, h₃, h₄, h₅⟩

end ForsytheCG