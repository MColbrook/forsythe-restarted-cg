module

public import RestartedCG.DualExtremeLimitOnTailStatement
public import RestartedCG.RayleighOrbit
public import RestartedCG.FiniteOrthogonalSimpleRealRoots
public import RestartedCG.FiniteOrthogonalRootHull

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 2000000 in
/-- The eventual monotonicity and endpoint separation of the extreme root. -/
theorem dualExtremeMonotoneOnTail :
  ∀ (X : Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ) (C a : ℕ → ℝ)
    (d : ℕ) (l r : ℝ) (right : Bool),
    d < X.card → l ∈ X → r ∈ X → (∀ x ∈ X, x ≤ l ∨ r ≤ x) →
    (∀ n, IsMonicOfDegree (K n) d) → (∀ n x, x ∈ X → 0 < ν n x) →
    (∀ n x, x ∈ X → (K n).eval x ≠ 0) →
    (∀ n (q : ℝ[X]), q.natDegree < d → ForsytheCG.finiteMoment X (ν n) (K n * q) = 0) →
    (∀ n, 0 < C n) →
    (∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2)) →
    (∀ᶠ n in atTop, a n ∈ Set.Ioo l r ∧ (K n).IsRoot (a n) ∧
      ∀ x, (K n).IsRoot x → if right then x ≤ a n else a n ≤ x) →
    (let endpoint := if right then r else l
     Tendsto (fun n ↦ (K (n + 1)).eval endpoint / (K n).eval endpoint) atTop (𝓝 1)) →
    (∃ N : ℕ, if right then Antitone (fun k ↦ a (k+N)) else Monotone (fun k ↦ a (k+N))) ∧
    ∃ L : ℝ, (if right then L < r else l < L) ∧ Tendsto a atTop (𝓝 L) := by
  classical
  intro X K ν C a d l r right hd hl hr hgap hK hν hKne hOrth hC hTrans hTail hRatio
  choose S hCard hFact hRoots hBetween hSeparate using
    fun n ↦ finiteOrthogonalSimpleRealRoots X (ν n) (K n) d (hK n) hd (hν n) (hOrth n)
  let B : ℝ := ∑ x ∈ X, |x|
  have hBounds (x : ℝ) (hx : x ∈ X) : -B ≤ x ∧ x ≤ B := by
    have hle : |x| ≤ B :=
      Finset.single_le_sum (fun x _ ↦ abs_nonneg x) hx
    exact abs_le.mp hle
  have hBound (n : ℕ) (x : ℝ) (hx : x ∈ S n) : |x| ≤ B :=
    abs_le.mpr (finiteOrthogonalRootHull X (ν n) (K n) d (-B) B x (hK n) hd (hν n)
      (hOrth n) hBounds ((hRoots n x).mpr hx))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  let S' (n : ℕ) := S (n + N)
  let K' (n : ℕ) := K (n + N)
  let a' (n : ℕ) := a (n + N)
  let ν' (n : ℕ) := ν (n + N)
  let C' (n : ℕ) := C (n + N)
  have hLoc (n : ℕ) : a' n ∈ Set.Ioo l r := (hN (n + N) (by omega)).1
  have hRoot (n : ℕ) : a' n ∈ S' n :=
    (hRoots (n + N) _).mp (hN (n + N) (by omega)).2.1
  have hExt (n : ℕ) (x : ℝ) (hx : x ∈ S' n) :
      if right then x ≤ a' n else a' n ≤ x :=
    (hN (n + N) (by omega)).2.2 x ((hRoots (n + N) x).mpr hx)
  have hTrans' (n : ℕ) (x : ℝ) (hx : x ∈ X) :
      ν' (n + 2) x * ((K' (n + 1)).eval x) ^ 2 =
        C' n * (ν' n x * ((K' n).eval x) ^ 2) := by
    simpa only [ν', K', C', Nat.add_right_comm n 2 N, Nat.add_right_comm n 1 N] using
      hTrans (n + N) x hx
  have hRatio' :
      let b := if right then r else l
      Tendsto (fun n ↦ (K' (n + 1)).eval b / (K' n).eval b) atTop (𝓝 1) := by
    simpa only [K', Function.comp_def, Nat.add_right_comm _ 1 N] using
      hRatio.comp (tendsto_add_atTop_nat N)
  cases right
  · obtain ⟨hmono, L, hL, hLim⟩ :=
      ForsytheCG.leftExtremeRootLimitForDualOrbit X S' K' ν' a' C' d l r B hgap hl hLoc
        (fun n ↦ ⟨hRoot n, fun x hx ↦ hExt n x hx⟩)
        (fun n x hx ↦ (hRoots (n + N) x).mpr hx) (fun n ↦ hCard _) (fun n ↦ hFact _)
        (fun n x hx ↦ hBound (n + N) x hx)
        (fun n ↦ hν _) (fun n ↦ hKne _) (fun n ↦ hOrth _) (fun n ↦ hC _) hTrans' hRatio'
    exact ⟨⟨N,hmono⟩,L,hL,(tendsto_add_atTop_iff_nat (f := a) N).mp hLim⟩
  · obtain ⟨hmono, L, hL, hLim⟩ :=
      ForsytheCG.rightExtremeRootLimitForDualOrbit X S' K' ν' a' C' d l r B hgap hr hLoc
        (fun n ↦ ⟨hRoot n, fun x hx ↦ hExt n x hx⟩)
        (fun n x hx ↦ (hRoots (n + N) x).mpr hx) (fun n ↦ hCard _)
        (fun n ↦ (hK _).monic) (fun n ↦ (hK _).natDegree_eq) (fun n ↦ hFact _)
        (fun n x hx ↦ hBound (n + N) x hx)
        (fun n ↦ hν _) (fun n ↦ hKne _) (fun n ↦ hOrth _) (fun n ↦ hC _) hTrans' hRatio'
    exact ⟨⟨N,hmono⟩,L,hL,(tendsto_add_atTop_iff_nat (f := a) N).mp hLim⟩

theorem dualExtremeLimitOnTail : DualExtremeLimitOnTail := by
  intro X K ν C a d l r right hd hl hr hgap hK hν hKne hOrth hC hTrans hTail hRatio
  exact (dualExtremeMonotoneOnTail X K ν C a d l r right hd hl hr hgap hK hν hKne hOrth hC hTrans hTail hRatio).2

end RestartedCG
