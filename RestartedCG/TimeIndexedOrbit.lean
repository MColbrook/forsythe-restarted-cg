module

public import RestartedCG.TimeIndexedOrbitStatement

@[expose] public section


namespace ForsytheCG

private theorem indexedComposition_split {E : Type} (F : ℕ → E → E) (m a k : ℕ) :
    indexedComposition F m (a + k) =
      indexedComposition F (m + a) k ∘ indexedComposition F m a := by
  induction k with
  | zero => simp [indexedComposition]
  | succ k ih =>
    rw [Nat.add_succ, indexedComposition, indexedComposition, ih, Nat.add_assoc] <;> rfl

theorem recoverTimeIndexedOrbit : RecoverTimeIndexedOrbit := by
  intro E F b u hb hOrbit
  let z : ℕ → E := fun n ↦ indexedComposition F (b 0) (n - b 0) (u 0)
  have hStep (n : ℕ) (hn : b 0 ≤ n) : z (n + 1) = F n (z n) := by
    dsimp [z]
    rw [show n + 1 - b 0 = (n - b 0) + 1 by omega, indexedComposition,
      show b 0 + (n - b 0) = n by omega] <;> rfl
  have hTrack (m n : ℕ) (hm : b 0 ≤ m) (hmn : m ≤ n) :
      z n = indexedComposition F m (n - m) (z m) := by
    dsimp [z]
    rw [show n - b 0 = (m - b 0) + (n - m) by omega,
      indexedComposition_split, show b 0 + (m - b 0) = m by omega] <;> rfl
  have hBlock (j : ℕ) : z (b j) = u j := by
    induction j with
    | zero => simp [z, indexedComposition]
    | succ j ih =>
      rw [hTrack (b j) (b (j + 1)) (hb.monotone (Nat.zero_le j))
        (hb (Nat.lt_succ_self j)).le, ih, hOrbit j]
  refine ⟨z, hStep, hBlock, ?_⟩
  intro j n hj _
  rw [hTrack (b j) n (hb.monotone (Nat.zero_le j)) hj, hBlock]

end ForsytheCG
