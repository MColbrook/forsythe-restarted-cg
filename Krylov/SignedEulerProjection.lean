module
public import Krylov.SignedEulerField
public import Krylov.SignedEulerSheet

@[expose] public section
noncomputable section
open Polynomial ProofProject Filter RestartedCG KrylovAnalysis
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

/-- The coefficients of the packed first-order field contracted against the
two exterior logarithmic multipliers. The polynomial quotient is continued
through the insertion node, so diagonal and off-diagonal entries use the
same formula. -/
theorem projected (s : ℕ) (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ) (q a : ℝ) :
    let Δ q := Lagrange.nodal Finset.univ (ξ q)
    let F := bareRawRestart s hs ξ η c H w
    let P (z : ℝ × ℝ) := canonicalMonicPolynomial s (ξ z.1) (w (z,0))
    let Q (z : ℝ × ℝ) := canonicalMonicPolynomial s (ξ z.1)
      (generalMonicSquaredWeightMap s (ξ z.1) (w (z,0)))
    let m := w ((q,a),0)
    let m₁ := generalMonicSquaredWeightMap s (ξ q) m
    let A := slope η P Q q
    let V := column η P Q F q
    let X (g : Fin 2) := sourceX (Δ q) (P (q,a)) (Q (q,a)) (c q) (η q g)
    Function.Injective (ξ q) → 0 < c q → (∑ i,m i)=1 →
    (finiteMomentGram s (ξ q) m).det≠0 → (finiteMomentGram s (ξ q) m₁).det≠0 →
    (∀ i,ξ q i≠a) → (∀ i h,ξ q i≠η q h) → (∀ h,η q h≠a) →
    (P (q,a)).eval a≠0 → (Q (q,a)).eval a≠0 →
    (∀ i,(P (q,a)).eval (ξ q i)*(Q (q,a)).eval (ξ q i)=c q) →
    (∀ h,(P (q,a)).eval (η q h)*(Q (q,a)).eval (η q h) = -c q) →
    bareCoreFactorCoordinates s (by omega) (ξ q) m=bareCoreFactorState s a 0 (c q) (H q) →
    (∀ g,kappa Δ c q a*A g a=2*X g a) ∧
      ∀ h g,tangent hs (Δ q) (c q) (η q h) (V g a)+ell Δ η c q h a*A g a =
        2*reducedDivDiff (X g) a (η q h) := by
  intro Δ F P Q m m₁ A V X hξ hc hm hG hG₁ hξa hξη hηa hPa hQa hcore hneg hcoord
  constructor
  · intro g; unfold kappa A slope X sourceX; ring
  · intro h g
    let E (t : ℝ) (i : Fin 2) := if i=g then t else 0
    let physical t := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ q) m (η q) (E t)
    let b (j : Fin s) := deriv (fun t => (physical t).1.2 j) 0
    let iU : Fin s := ⟨0,by omega⟩
    obtain ⟨hb,projection⟩ := signedExternalAtCycle s hs (ξ q) m (η q) g a (c q) (H q)
      hξ hc hm hG hG₁ hξa (fun i => hξη i g) (hηa g) hPa hQa hcore hneg hcoord
    have normal : b iU = A g a := hb.deriv
    have eqb : V g a=b := by
      funext j
      by_cases hj : j.val=0
      · have eqj : j=iU := Fin.ext hj
        change (if j.val=0 then A g a else _)=b j
        rw [if_pos hj,eqj,normal]
      · change (if j.val=0 then A g a else _)=b j
        rw [if_neg hj]
        change deriv (fun t => (physical t).1.2 j-bareRawBaseline s c H q j) 0=b j
        exact deriv_sub_const _
    rw [eqb,tangent_apply,←normal]
    exact projection (η q h) (hηa h) (hneg h)

end ForsytheKrylov.SignedEuler