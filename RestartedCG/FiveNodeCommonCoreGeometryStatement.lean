module

public import RestartedCG.FiveNodeRootGeometryStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- Both limiting cubics on a full five-node core occupy the same
three gaps. The signs of the primal values times the nodal derivative
at the missing gap's endpoints determine the closed interval for the
root of every limiting linear dual polynomial. -/
def FiveNodeCommonCoreGeometry : Prop :=
  ∀ (e : Fin 5 → ℝ) (Pe Po : ℝ[X]) (ue uo : ℝ → ℝ) (α h : ℝ),
    let J := Finset.univ.image e
    let D := Lagrange.nodal J id
    StrictMono e → 0 < h → IsMonicOfDegree Pe 3 → IsMonicOfDegree Po 3 →
    (∀ x ∈ J, 0 < ue x ∧ 0 < uo x) →
    (∀ q : ℝ[X], q.natDegree < 3 → (∑ x ∈ J, ue x * (Pe * q).eval x) = 0) →
    (∀ q : ℝ[X], q.natDegree < 3 → (∑ x ∈ J, uo x * (Po * q).eval x) = 0) →
    Pe * Po - C h = D * (X - C α) →
    ∃ (re ro : Fin 3 → ℝ) (j : Fin 3 → Fin 4),
      StrictMono j ∧
      (∀ i, re i ∈ Set.Ioo (e (j i).castSucc) (e (j i).succ) ∧
        ro i ∈ Set.Ioo (e (j i).castSucc) (e (j i).succ)) ∧
      Pe = (∏ i, (X - C (re i))) ∧ Po = (∏ i, (X - C (ro i))) ∧
      j 0 = 0 ∧ j 2 = 3 ∧
      ((j 1 = 2 ∧ e 2 < α ∧ re 1 < α ∧ α < re 2 ∧ ro 1 < α ∧ α < ro 2 ∧
        Pe.eval α < 0 ∧ Po.eval α < 0 ∧
        (∀ z ∈ Set.Icc (e 1) (e 2), 0 < Pe.eval z * Po.eval z) ∧
        (∀ p : ℝ[X], p = Pe ∨ p = Po →
          p.eval (e 1) * D.derivative.eval (e 1) < 0 ∧
          0 < p.eval (e 2) * D.derivative.eval (e 2))) ∨
       (j 1 = 1 ∧ α < e 2 ∧ re 0 < α ∧ α < re 1 ∧ ro 0 < α ∧ α < ro 1 ∧
        0 < Pe.eval α ∧ 0 < Po.eval α ∧
        (∀ z ∈ Set.Icc (e 2) (e 3), 0 < Pe.eval z * Po.eval z) ∧
        (∀ p : ℝ[X], p = Pe ∨ p = Po →
          p.eval (e 2) * D.derivative.eval (e 2) < 0 ∧
          0 < p.eval (e 3) * D.derivative.eval (e 3))))

/-- The signs at the endpoints of the missing gap constrain the root
of the limiting linear dual polynomial even when a weight is zero. -/
def FiveNodeCoreLinearRootInGap : Prop :=
  ∀ (J : Finset ℝ) (l r h : ℝ) (u : ℝ → ℝ) (P R : ℝ[X]),
    let D := Lagrange.nodal J id
    l ∈ J → r ∈ J → 0 < h → IsMonicOfDegree R 1 →
    (∀ x ∈ J, 0 ≤ u x) →
    (∀ x ∈ J, u x * P.eval x = h * R.eval x / D.derivative.eval x) →
    P.eval l * D.derivative.eval l < 0 → 0 < P.eval r * D.derivative.eval r →
    ∃ θ ∈ Set.Icc l r, R = X - C θ

end RestartedCG
