module

public import RestartedCG.PrescribedFloquetForcingStatement
public import RestartedCG.QuarticExampleFloquetError
public import RestartedCG.QuarticExampleContractions

@[expose] public section


namespace ForsytheCG

private theorem prescribedStartPositive : 0 < prescribedStart := by
  have hNreal : (prescribedStart : ℝ) = supplementDyadic 1200000000 := prescribedCGScales.2.2.2.2.2
  have hR : (2 : ℝ) ≤ prescribedStart := by
    rw [hNreal, ← show supplementDyadic 1 = 2 from zpow_one _]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hN : 2 ≤ prescribedStart := by exact_mod_cast hR
  exact (show 0 < (2 : ℕ) from Nat.zero_lt_succ _).trans_le hN

attribute [local irreducible] prescribedStart

theorem prescribedHarmonicTime_step (k : ℕ) :
    prescribedHarmonicTime (k+1) = prescribedHarmonicTime k+((prescribedStart+k : ℕ) : ℝ)⁻¹ := by
  simp only [prescribedHarmonicTime, ProofProject.harmonicMeshTime_succ]
  rw [show prescribedStart-1+k+1 = prescribedStart+k by have := prescribedStartPositive; omega, one_div]

private theorem harmonicMeshTime_Ico (N : ℕ) (hN : 0 < N) (k : ℕ) :
    ProofProject.harmonicMeshTime (N-1) k = ∑ n ∈ Finset.Ico N (N+k), (n : ℝ)⁻¹ := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, ProofProject.harmonicMeshTime_zero]
  | succ k ih =>
    rw [ProofProject.harmonicMeshTime_succ,ih,show N-1+k+1 = N+k by omega,one_div,
      ← Finset.sum_Ico_succ_top (Nat.le_add_right N k)]
    rfl

theorem prescribedHarmonicTime_eq (k : ℕ) :
    prescribedHarmonicTime k = ∑ n ∈ Finset.Ico prescribedStart (prescribedStart+k), (n : ℝ)⁻¹ :=
  harmonicMeshTime_Ico prescribedStart prescribedStartPositive k

set_option maxHeartbeats 900000 in
theorem prescribedFloquetForcing : PrescribedFloquetForcing := by
  intro E _ _ F R G G' γ P Q B K D δ τ t A reconstruct hB hPQ hTime hG hF hR
  have hN := prescribedStartPositive
  have ht (k : ℕ) : 0 < t k := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hτ (k : ℕ) : τ (k+1) = τ k+t k := prescribedHarmonicTime_step k
  have hStep (k : ℕ) : ∃ NL RM : E → E,
      (∀ x, ‖x‖ ≤ δ → F (t k) (reconstruct k x) =
        reconstruct (k+1) ((1+(t k) • B) x+(t k) • NL x+(t k)^2 • RM x)) ∧
      (∀ x, ‖x‖ ≤ δ →
        ‖NL x‖ ≤ supplementDyadic 250000000*‖x‖^2 ∧ ‖RM x‖ ≤ supplementDyadic 410000000) ∧
      (∀ x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
        ‖NL x-NL y‖ ≤ supplementDyadic 250000000*(‖x‖+‖y‖)*‖x-y‖ ∧
        ‖RM x-RM y‖ ≤ supplementDyadic 410000000*‖x-y‖) := by
    have hH := hTime (τ k) (t k) (ht k).le
    have hH' :
        ‖γ (τ k)+(t k) • G (γ (τ k))-γ (τ (k+1))‖ ≤ D^2*(t k)^2 ∧
        ‖P (τ (k+1))-P (τ k)‖ ≤ K*(t k) ∧
        ‖P (τ (k+1))-P (τ k)-(t k) • (A (τ k)*P (τ k)-P (τ k)*B)‖ ≤ K*(t k)^2 := by
      rw [hτ]
      exact hH
    have hInv (x : E) : Q (τ (k+1)) (P (τ (k+1)) x) = x :=
      congrArg (fun L : E →L[ℝ] E ↦ L x) (hPQ (τ (k+1))).2.2.2
    obtain ⟨NL,RM,hF',hVal,hLip⟩ := prescribedFloquetError E (F (t k)) G (R (t k)) G'
      (γ (τ k)) (γ (τ (k+1))) B (P (τ k)) (P (τ (k+1))) (Q (τ (k+1))) (t k)
      (ht k) hB (hPQ (τ k)).1 (hPQ (τ (k+1))).2.1 hInv
      hH'.1 hH'.2.1 hH'.2.2
      (fun v hv ↦ (hG k v hv).1) (fun v hv ↦ (hG k v hv).2) (hF k) (hR k)
    refine ⟨NL,RM,?_,hVal,hLip⟩
    intro x hx
    have he := congrArg (P (τ (k+1))) (hF' x hx)
    have hApply (y : E) : P (τ (k+1)) (Q (τ (k+1)) y) = y :=
      congrArg (fun L : E →L[ℝ] E ↦ L y) (hPQ (τ (k+1))).2.2.1
    rw [hApply] at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  classical
  choose NL RM hEq hVal hLip using hStep
  exact ⟨NL,RM,hEq,hVal,hLip⟩

end ForsytheCG
