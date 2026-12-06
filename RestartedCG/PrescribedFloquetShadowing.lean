module

public import RestartedCG.PrescribedFloquetShadowingStatement
public import RestartedCG.PrescribedGreenFixedPoint
public import RestartedCG.PrescribedGreenNonlinearRows
public import RestartedCG.PrescribedFloquetProductOrder
public import RestartedCG.QuarticExampleFloquetProducts

@[expose] public section


namespace ForsytheCG

attribute [local irreducible] prescribedStart

private theorem selectedInverseProducts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (B S U : E →L[ℝ] E)
    (hProd : ∀ n k, N ≤ n → n ≤ k → ∃ W : E →L[ℝ] E,
      prescribedFloquetForward B n k * W = 1 ∧ W * prescribedFloquetForward B n k = 1 ∧
      ‖prescribedFloquetForward B n k * S‖ ≤ supplementDyadic 100000000 * ((n : ℝ) / k) ^ (3/4 : ℝ) ∧
      ‖W * U‖ ≤ supplementDyadic 100000000 * ((k : ℝ) / n) ^ (1/4 : ℝ)) :
    ∃ W : ℕ → ℕ → E →L[ℝ] E,
      (∀ n k, N ≤ n → n ≤ k →
        prescribedFloquetForward B n k * W n k = 1 ∧ W n k * prescribedFloquetForward B n k = 1 ∧
        ‖prescribedFloquetForward B n k * S‖ ≤ supplementDyadic 100000000 * ((n : ℝ) / k) ^ (3/4 : ℝ) ∧
        ‖W n k * U‖ ≤ supplementDyadic 100000000 * ((k : ℝ) / n) ^ (1/4 : ℝ)) ∧
      (∀ n k, ¬ (N ≤ n ∧ n ≤ k) → W n k = 1) := by
  let W (n k : ℕ) : E →L[ℝ] E :=
    @dite (E →L[ℝ] E) (N ≤ n ∧ n ≤ k) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (hProd n k h.1 h.2)) (fun _ ↦ 1)
  refine ⟨W, ?_, fun n k h ↦ dif_neg h⟩
  intro n k hn hnk
  have hs := Classical.choose_spec (hProd n k hn hnk)
  simpa only [W, dif_pos (And.intro hn hnk)] using hs

private theorem selectedGreenKernels (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B S U : E →L[ℝ] E) (N : ℕ)
    (hBS : Commute B S) (hBU : Commute B U) (hS : S * S = S) (hSU : S * U = 0)
    (hProd : ∀ n k, N ≤ n → n ≤ k → ∃ W : E →L[ℝ] E,
      prescribedFloquetForward B n k * W = 1 ∧ W * prescribedFloquetForward B n k = 1 ∧
      ‖prescribedFloquetForward B n k * S‖ ≤ supplementDyadic 100000000 * ((n : ℝ) / k) ^ (3/4 : ℝ) ∧
      ‖W * U‖ ≤ supplementDyadic 100000000 * ((k : ℝ) / n) ^ (1/4 : ℝ)) :
    let A (k : ℕ) : E →L[ℝ] E := 1 + (k : ℝ)⁻¹ • B
    ∃ st cu : ℕ → ℕ → E →L[ℝ] E,
      (∀ k y, S (A (N + k) y) = A (N + k) (S y)) ∧
      (∀ n k y, S (st (N + n) (N + k) y) = st (N + n) (N + k) y) ∧
      (∀ n k y, S (cu (N + n) (N + k) y) = 0) ∧
      (∀ k y, st (N + k) (N + k) y = S y) ∧
      (∀ k y, cu (N + k) (N + k) y = U y) ∧
      (∀ n k, k ≤ n → ∀ y, st (N + (n + 1)) (N + k) y =
        A (N + n) (st (N + n) (N + k) y)) ∧
      (∀ n k, n < k → ∀ y, A (N + n) (cu (N + n) (N + k) y) =
        cu (N + (n + 1)) (N + k) y) ∧
      (∀ n k, n ≤ k → ∀ y, cu (N + n) (N + (k + 1)) (A (N + k) y) =
        cu (N + n) (N + k) y) ∧
      (∀ n j, ‖cu (N + n) (N + (n + j))‖ ≤
        supplementDyadic 100000000 * (((N + (n + j) : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) ∧
      (∀ n i, i < n → ‖st (N + n) (N + i + 1)‖ ≤
        supplementDyadic 100000000 * (((N + i + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (3/4 : ℝ)) ∧
      (∀ n i, ‖cu (N + n) (N + (n + i) + 1)‖ ≤
        supplementDyadic 100000000 * (((N + (n + i) + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ)) := by
  intro A
  let V := prescribedFloquetForward B
  obtain ⟨W, hW, hElse⟩ := selectedInverseProducts E N B S U hProd
  let st (n k : ℕ) := V k n * S
  let cu (n k : ℕ) := W n k * U
  have hSbound (n i : ℕ) (hi : i < n) :
      ‖st (N + n) (N + i + 1)‖ ≤ supplementDyadic 100000000 *
        (((N + i + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (3/4 : ℝ) :=
    (hW (N + i + 1) (N + n) ((Nat.le_add_right N i).trans (Nat.le_succ _)) (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left hi N)).2.2.1
  have hUbound (n i : ℕ) :
      ‖cu (N + n) (N + (n + i) + 1)‖ ≤ supplementDyadic 100000000 *
        (((N + (n + i) + 1 : ℕ) : ℝ) / ((N + n : ℕ) : ℝ)) ^ (1/4 : ℝ) :=
    (hW (N + n) (N + (n + i) + 1) (Nat.le_add_right _ _)
      ((Nat.add_le_add_left (Nat.le_add_right n i) N).trans (Nat.le_succ _))).2.2.2
  obtain ⟨hAcomm, hsImg, huImg, hk₀, hu₀, hsStep, huLeft, huRight⟩ :=
    prescribedFloquetKernelEvolution (E →L[ℝ] E) B S U W N hBS hBU hS hSU
      (fun n k hn hnk ↦ ⟨(hW n k hn hnk).1, (hW n k hn hnk).2.1⟩)
      hElse
  let ap (x : E) (L : E →L[ℝ] E) : E := L x
  refine ⟨st, cu,
    (fun k y ↦ congrArg (ap y) (hAcomm (N + k))),
    (fun n k y ↦ congrArg (ap y) (hsImg _ _)), (fun n k y ↦ congrArg (ap y) (huImg _ _)),
    (fun k y ↦ congrArg (ap y) (hk₀ _)), (fun k y ↦ congrArg (ap y) (hu₀ _ (Nat.le_add_right _ _))),
    ?_, ?_, ?_,
    (fun n j ↦ (hW (N + n) (N + (n + j)) (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.le_add_right n j) N)).2.2.2), hSbound, hUbound⟩
  · intro n k h y
    have h' := hsStep (N + n) (N + k) (Nat.add_le_add_left h N)
    rw [Nat.add_assoc] at h'
    exact congrArg (ap y) h'
  · intro n k h y
    have h' := huLeft (N + n) (N + k) (Nat.le_add_right _ _) (Nat.add_lt_add_left h N)
    rw [Nat.add_assoc] at h'
    exact congrArg (ap y) h'
  · intro n k h y
    have h' := huRight (N + n) (N + k) (Nat.le_add_right _ _) (Nat.add_le_add_left h N)
    rw [Nat.add_assoc] at h'
    exact congrArg (ap y) h'


theorem prescribedFloquetShadowing : PrescribedFloquetShadowing := by
  intro E _ _ _ _ B S U nonlinear remainder N L R δ hBS hBU hSplit hS hSU hB hStable hBackward hValue hDiff
  let A (k : ℕ) : E →L[ℝ] E := 1 + (k : ℝ)⁻¹ • B
  have hProd := prescribedFloquetProducts (E →L[ℝ] E) B S U hB hStable hBackward
  obtain ⟨st, cu, hAcomm, hsImg, huImg, hs₀, hu₀, hsStep, huLeft, huRight,
      hCuBound, hSbound, hUbound⟩ :=
    selectedGreenKernels E B S U N hBS hBU hS hSU hProd
  obtain ⟨hSum, hMap, hLip⟩ := prescribedGreenNonlinearRows E st cu nonlinear remainder
    hSbound hUbound hValue hDiff
  exact prescribedGreenFixedPoint E A st cu S U nonlinear remainder
    (fun y ↦ congrArg (fun L : E →L[ℝ] E ↦ L y) hSplit)
    hAcomm hsImg huImg hs₀ hu₀ hsStep huLeft huRight hCuBound hSum hMap hLip

end ForsytheCG

