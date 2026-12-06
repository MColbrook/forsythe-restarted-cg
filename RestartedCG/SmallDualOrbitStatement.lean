module

public import RestartedCG.RayleighStatement

@[expose] public section


open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheCG

set_option linter.unusedVariables false in
/-- Each stable sign-changing gap contains exactly one root of the degree-d monic dual polynomial. -/
def FactorInStableSignGaps : Prop :=
  ∀
    (K : ℕ → ℝ[X]) (d : ℕ)
    (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = d)
    (hstart : ∀ i, (K 0).eval (l i) * (K 0).eval (r i) < 0)
    (hstable : ∀ n i,
      (0 < (K n).eval (l i) * (K 0).eval (l i)) ∧
      (0 < (K n).eval (r i) * (K 0).eval (r i))),
    ∃ a : ℕ → Fin d → ℝ,
      (∀ n i, l i < a n i ∧ a n i < r i ∧ (K n).eval (a n i) = 0) ∧
      (∀ n, StrictMono (a n)) ∧
      (∀ n, K n = ∏ i : Fin d, (Polynomial.X - Polynomial.C (a n i)))

set_option linter.unusedVariables false in
/-- All evaluations of the degree-at-most-two dual polynomials converge after the gaps have become fixed. -/
def SmallDualEvaluationLimits : Prop :=
  ∀
    (X : Finset ℝ) (ν : ℕ → ℝ → ℝ) (K : ℕ → ℝ[X]) (C : ℕ → ℝ)
    (d : ℕ) (hd : d ≤ 2) (l r : Fin d → ℝ)
    (hlr : ∀ i, l i < r i) (hsep : ∀ i j, i < j → r i ≤ l j)
    (hgap : ∀ i, l i ∈ X ∧ r i ∈ X ∧ ∀ x ∈ X, x ≤ l i ∨ r i ≤ x)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = d)
    (hstart : ∀ i, (K 0).eval (l i) * (K 0).eval (r i) < 0)
    (hstable : ∀ n i,
      (0 < (K n).eval (l i) * (K 0).eval (l i)) ∧
      (0 < (K n).eval (r i) * (K 0).eval (r i)))
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval (x : ℝ) ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval (x : ℝ)) ^ 2 = C n * (ν n x * ((K n).eval (x : ℝ)) ^ 2))
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1)),
    ∃ KLim : ℝ → ℝ, ∀ x, Tendsto (fun n ↦ (K n).eval (x : ℝ)) atTop (𝓝 (KLim x))

set_option linter.unusedVariables false in
/-- The dual signs along a finite support are stable after a common even index. -/
def EventuallyStableDualSigns : Prop :=
  ∀
    (X : Finset ℝ) (K : ℕ → ℝ[X])
    (hnonzero : ∀ n x, x ∈ X → (K n).eval (x : ℝ) ≠ 0)
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1)),
    ∃ N : ℕ, ∀ n x, x ∈ X → 0 < (K (2*N+n)).eval (x : ℝ) * (K (2*N)).eval (x : ℝ)

set_option linter.unusedVariables false in
/-- The dual sign changes are the complement of the primal sign changes on the ordered nodes. -/
def DualGapsFromAlternatingMultipliers : Prop :=
  ∀
    (m s : ℕ) (nodes : Fin (m + 1) → ℝ) (P K B : Fin (m + 1) → ℝ)
    (hNodes : StrictMono nodes) (hP : ∀ i, P i ≠ 0)
    (hrel : ∀ i, K i = B i * P i)
    (halt : ∀ i : Fin m, B i.castSucc * B i.succ < 0)
    (hcount : (Finset.univ.filter (fun i : Fin m ↦ P i.castSucc * P i.succ < 0)).card = s),
    ∃ iGap : Fin (m-s) → Fin m,
      (∀ i, nodes (iGap i).castSucc < nodes (iGap i).succ) ∧
      (∀ i j, i < j → nodes (iGap i).succ ≤ nodes (iGap j).castSucc) ∧
      (∀ i j, nodes j ≤ nodes (iGap i).castSucc ∨ nodes (iGap i).succ ≤ nodes j) ∧
      (∀ i, K (iGap i).castSucc * K (iGap i).succ < 0)

set_option linter.unusedVariables false in
/-- Limits of the even and odd weights in finite spectral coordinates at small dual degree. -/
def SmallDualParityConvergenceFromSpectralData : Prop :=
  ∀
    (X : Finset ℝ) (m s : ℕ) (hd : m - s ≤ 2)
    (nodes : Fin (m + 1) → ℝ) (hNodes : StrictMono nodes)
    (hX : X = Finset.univ.image nodes)
    (ν : ℕ → ℝ → ℝ) (K P : ℕ → ℝ[X]) (C H : ℕ → ℝ)
    (w : ℕ → ↥X → ℝ) (c pe po : ↥X → ℝ) (h : ℝ)
    (hmonic : ∀ n, (K n).Monic) (hdeg : ∀ n, (K n).natDegree = m - s)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < m - s → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval (x : ℝ)) ^ 2 = C n * (ν n x * ((K n).eval (x : ℝ)) ^ 2))
    (hE : ∀ x ∈ X, Tendsto (fun n ↦ (K (n + 1)).eval (x : ℝ) / (K n).eval (x : ℝ)) atTop (𝓝 1))
    (hHH : ∀ n, 0 < H n) (hww : ∀ n x, 0 < w n x)
    (hh : 0 < h) (hc : ∀ x, c x ≠ 0)
    (halt : ∀ (i : Fin m) (x y : ↥X), (x : ℝ) = nodes i.castSucc →
      (y : ℝ) = nodes i.succ → c x * c y < 0)
    (hprod : ∀ x, pe x * po x = h)
    (hP : ∀ n (x : ↥X), (P n).eval (x : ℝ) ≠ 0)
    (hcount : ∀ n, (Finset.univ.filter (fun i : Fin m ↦
      (P n).eval (nodes i.castSucc) * (P n).eval (nodes i.succ) < 0)).card = s)
    (hdual : ∀ n (x : ↥X), w n x * (P n).eval (x : ℝ) = H n * (c x * (K n).eval (x : ℝ)))
    (hH : Tendsto H atTop (𝓝 h))
    (hpe : ∀ x : ↥X, Tendsto (fun n ↦ (P (2*n)).eval (x : ℝ)) atTop (𝓝 (pe x)))
    (hpo : ∀ x : ↥X, Tendsto (fun n ↦ (P (2*n+1)).eval (x : ℝ)) atTop (𝓝 (po x))),
    ∃ we wo : ↥X → ℝ,
      Tendsto (fun n ↦ w (2*n)) atTop (𝓝 we) ∧
      Tendsto (fun n ↦ w (2*n+1)) atTop (𝓝 wo)

end ForsytheCG
