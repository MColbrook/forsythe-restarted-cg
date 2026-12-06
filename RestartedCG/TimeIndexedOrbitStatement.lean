module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Compose the maps with indices from start through start + length − 1
in increasing time order. -/
def indexedComposition {E : Type} (F : ℕ → E → E) (start : ℕ) : ℕ → E → E
  | 0 => id
  | k + 1 => F (start + k) ∘ indexedComposition F start k

/-- A block orbit of the nonautonomous maps determines an exact orbit at every index. The last
equality specifies the recovery within each block. -/
def RecoverTimeIndexedOrbit : Prop :=
  ∀ (E : Type) (F : ℕ → E → E) (b : ℕ → ℕ) (u : ℕ → E),
    StrictMono b →
    (∀ j, u (j + 1) = indexedComposition F (b j) (b (j + 1) - b j) (u j)) →
    ∃ z : ℕ → E,
      (∀ n ≥ b 0, z (n + 1) = F n (z n)) ∧ (∀ j, z (b j) = u j) ∧
      (∀ j n, b j ≤ n → n ≤ b (j + 1) →
        z n = indexedComposition F (b j) (n - b j) (u j))

end ForsytheCG
