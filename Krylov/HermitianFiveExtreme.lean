module
public import RestartedCG.FiveNodeGoodExteriorConvergence
public import RestartedCG.FiveNodeTestIntervalStatement

/-! # Convergence of the single extreme reciprocal dual root

This is the extreme-root step of the authors'
`RestartedCG.fiveNodeGoodExteriorConvergence`. The endpoint ratio and the
subsequence data are passed directly from the Hermitian dual identity.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian

theorem five_extreme_converges (J A : Finset ℝ) (l r : ℝ) (exteriorRight : Bool)
    (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ) (H : ℕ → ℝ) :
    let S := J∪A
    let d := A.card+1
    let DA := Lagrange.nodal A id
    d < S.card → l∈J → r∈J → l<r → (∀ x∈S, x≤l ∨ r≤x) →
    (∀ g∈A, if exteriorRight then r<g else g<l) →
    (∀ n, (K n).IsMonicOfDegree d) →
    (∀ n x, x∈S → 0<ν n x) → (∀ n x, x∈S → (K n).eval x≠0) →
    (∀ n (q : ℝ[X]), q.natDegree < d → (∑ x∈S, ν n x*(K n*q).eval x)=0) →
    (∀ n, 0<H n) →
    (∀ n x, x∈S → ν (n+2) x*((K (n+1)).eval x)^2=H n/H (n+1)*(ν n x*((K n).eval x)^2)) →
    (∀ᶠ n in atTop, (K n).eval l*(K n).eval r<0) →
    (∀ x∈J, Tendsto (fun n ↦ (K (n+1)).eval x/(K n).eval x) atTop (𝓝 1)) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, ∃ θ∈Set.Icc l r, StrictMono ψ ∧
      tendstoPolynomialCoefficients (fun k ↦ K (φ (ψ k))) (DA*(X-C θ))) →
    ∃ G : ℝ[X], ∀ t, Tendsto (fun k ↦ (K k).eval t) atTop (𝓝 (G.eval t)) := by
  classical
  intro S d DA hd hl hr hlr hGap hSide hK hν hKne hOrth hH hTrans hKsign hRatio hCl
  have hinS (x) (hx : x∈J) : x∈S := Finset.mem_union_left _ hx
  have hSub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (θ : ℝ), StrictMono ψ ∧ θ ∈ Set.Icc l r ∧
        ∀ j, Tendsto (fun n ↦ (K (φ (ψ n))).coeff j) atTop
          (𝓝 ((DA * (X - C θ)).coeff j)) := by
    obtain ⟨ψ,θ,hθ,hψ,hk⟩ := hCl φ hφ
    exact ⟨ψ,θ,hψ,hθ,hk⟩
  obtain ⟨N, t, hLoc, hFact, hConv⟩ :=
    fiveNodeExtremeGapSelection A K l r exteriorRight hlr hSide hK hKsign hSub
  let a (n : ℕ) := t n none
  let K' (n : ℕ) := K (N + n)
  let ν' (n : ℕ) := ν (N + n)
  let C' (n : ℕ) := H (N + n) / H (N + n + 1)
  let e := !exteriorRight
  have hE : ∀ᶠ n in atTop, a n ∈ Set.Ioo l r ∧ (K' n).IsRoot (a n) ∧
      ∀ x, (K' n).IsRoot x → if e then x ≤ a n else a n ≤ x := by
    apply Eventually.of_forall
    intro n
    have h := hLoc n
    cases exteriorRight <;> exact h
  have hLimRatio :
      let x := if e then r else l
      Tendsto (fun n ↦ (K' (n + 1)).eval x / (K' n).eval x) atTop (𝓝 1) := by
    let x := if e then r else l
    have hx : x ∈ J := by dsimp only [x]; split_ifs <;> assumption
    have hShift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
      simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
    simpa only [K', Function.comp_def, Nat.add_assoc] using (hRatio x hx).comp hShift
  obtain ⟨θ, hStrict, hθ⟩ :=
    dualExtremeLimitOnTail S K' ν' C' a d l r e hd (hinS l hl) (hinS r hr) hGap
      (fun n ↦ hK (N + n)) (fun n ↦ hν (N + n)) (fun n ↦ hKne (N + n)) (fun n ↦ hOrth (N + n))
      (fun n ↦ div_pos (hH _) (hH _))
      (fun n x hx ↦ by simpa only [ν', K', C', Nat.add_assoc] using hTrans (N + n) x hx)
      hE hLimRatio
  have hθGap : θ ∈ Set.Icc l r := isClosed_Icc.mem_of_tendsto hθ
    (Eventually.of_forall fun n ↦ ⟨(hLoc n).1.1.le, (hLoc n).1.2.le⟩)
  let G := DA * (X - C θ)
  have hKEval (z : ℝ) : Tendsto (fun n ↦ (K n).eval z) atTop (𝓝 (G.eval z)) := by
    have hProduct : Tendsto (fun n ↦ ∏ g : ↥A, (z - t n (some g))) atTop
        (𝓝 (∏ g : ↥A, (z - (g : ℝ)))) :=
      tendsto_finsetProd _ fun g _ ↦ (tendsto_const_nhds (x := z)).sub (hConv g)
    have hEq : G.eval z = (z - θ) * ∏ g : ↥A, (z - (g : ℝ)) := by
      simp only [G, DA, eval_mul, eval_sub, eval_X, eval_C, Lagrange.eval_nodal, id_eq]
      rw [← Finset.prod_coe_sort, mul_comm]
    have hKseq (n : ℕ) : (K (N + n)).eval z = (z - a n) * ∏ g : ↥A, (z - t n (some g)) := by
      rw [hFact n, eval_prod]
      simp only [eval_sub, eval_X, eval_C, Fintype.prod_option, a]
    have hL : Tendsto (fun n ↦ (K (N + n)).eval z) atTop (𝓝 (G.eval z)) := by
      simp only [hKseq, hEq]
      exact ((tendsto_const_nhds (x := z)).sub hθ).mul hProduct
    exact (tendsto_add_atTop_iff_nat (f := fun n ↦ (K n).eval z) N).mp
      (by simpa only [Nat.add_comm N] using hL)
  exact ⟨G,hKEval⟩
end ForsytheKrylov.Hermitian
