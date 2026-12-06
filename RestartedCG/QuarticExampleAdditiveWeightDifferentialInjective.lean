module

public import RestartedCG.QuarticExampleWeightedCenter

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Injectivity of the full scalar-to-weight differential from the
kernel of its normal block, including the off-diagonal recovery-root
derivative and either additive or logarithmic exterior coordinates. -/
theorem prescribedWeightDifferential_injective_of_normal
    (d : RestartFourAlgebraicData) (q a : ℝ)
    (L : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ))
    (offdiag : Fin 4 → ℝ) (exteriorScale : Fin 2 → ℝ)
    (hScale : ∀ g, exteriorScale g ≠ 0)
    (hNormal : ∀ n : Fin 4 → ℝ, prescribedKwt d q a n = 0 → n = 0)
    (hRoot : ∀ x, L x 0 = x 0)
    (hRows : ∀ x (i : Fin 4), L x (i.succ.castAdd 2) =
      prescribedKwt d q a (fun j : Fin 4 ↦ x (j.succ.castAdd 2)) i + x 0 * offdiag i)
    (hExternal : ∀ x (g : Fin 2), L x (Fin.natAdd 5 g) = exteriorScale g * x (Fin.natAdd 5 g)) :
    Function.Injective L := by
  have hKernel (x : Fin 7 → ℝ) (hx : L x = 0) : x = 0 := by
    have h₀ : x 0 = 0 := (hRoot x).symm.trans (congrFun hx 0)
    let n (i : Fin 4) := x (i.succ.castAdd 2)
    have hKn : prescribedKwt d q a n = 0 := by
      funext i
      have h := congrFun hx (i.succ.castAdd 2)
      rw [hRows, h₀, zero_mul, add_zero] at h
      exact h
    have hn := hNormal n hKn
    have hExt (g : Fin 2) : x (Fin.natAdd 5 g) = 0 := by
      have h := congrFun hx (Fin.natAdd 5 g)
      rw [hExternal] at h
      exact (mul_eq_zero.mp h).resolve_left (hScale g)
    funext i
    fin_cases i
    · exact h₀
    · exact congrFun hn 0
    · exact congrFun hn 1
    · exact congrFun hn 2
    · exact congrFun hn 3
    · exact hExt 0
    · exact hExt 1
  intro x y h
  apply sub_eq_zero.mp
  apply hKernel
  rw [map_sub, h, sub_self]

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightDifferential_injective_of_normal
