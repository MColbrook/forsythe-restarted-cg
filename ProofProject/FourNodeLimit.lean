module

public import ProofProject.Orientation

@[expose] public section


/-!
# Limiting algebra on a resonant four-node face
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eventually_atTop_of_even_odd {p : ℕ → Prop}
    (he : ∀ᶠ n in atTop, p (2 * n))
    (ho : ∀ᶠ n in atTop, p (2 * n + 1)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp he
  obtain ⟨No, hNo⟩ := eventually_atTop.mp ho
  refine eventually_atTop.mpr ⟨2 * max Ne No + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hNe k (by omega)
  · exact hNo k (by omega)

/-- Four distinct nodal values determine the limiting monic quartic. -/
theorem fourNode_limit_factorization
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {aE bE aO bO h : ℝ}
    (hprod : ∀ i ∈ S,
      twoStepLimitEval aE bE (lam i) *
        twoStepLimitEval aO bO (lam i) = h) :
    twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO =
      fourNodeNodal lam S + Polynomial.C h := by
  let P := twoStepLimitPolynomial aE bE
  let Q := twoStepLimitPolynomial aO bO
  let R := fourNodeNodal lam S
  let d := P * Q - R - Polynomial.C h
  have hPQ : Polynomial.IsMonicOfDegree (P * Q) 4 := by
    dsimp [P, Q]
    simpa using (twoStepLimitPolynomial_isMonicOfDegree aE bE).mul
      (twoStepLimitPolynomial_isMonicOfDegree aO bO)
  have hR : Polynomial.IsMonicOfDegree R 4 := by
    refine ⟨?_, ?_⟩
    · dsimp [R, fourNodeNodal]
      simpa [hS] using Lagrange.natDegree_nodal (s := S) (v := lam)
    · exact Lagrange.nodal_monic
  have hPQR : (P * Q - R).natDegree < 4 :=
    hPQ.natDegree_sub_lt (by omega) hR
  have hC : (Polynomial.C h).natDegree < 4 := by
    rw [Polynomial.natDegree_C]
    omega
  have hdNat : d.natDegree < 4 := by
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hPQR hC)
  have hddeg : d.degree < (4 : WithBot ℕ) := by
    by_cases hd : d = 0
    · rw [hd, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 4
    · exact (Polynomial.natDegree_lt_iff_degree_lt hd).mp hdNat
  have hdeval : ∀ i ∈ S, d.eval (lam i) = 0 := by
    intro i hi
    dsimp [d, P, Q, R]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, twoStepLimitPolynomial_eval]
    have hRzero : (fourNodeNodal lam S).eval (lam i) = 0 := by
      simp [fourNodeNodal, Lagrange.eval_nodal_at_node hi]
    rw [hRzero, hprod i hi]
    ring
  have hddegS : d.degree < (S.card : WithBot ℕ) := by
    simpa [hS] using hddeg
  have hdzero := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    S hlam.injOn hddegS hdeval
  dsimp [d, P, Q, R] at hdzero ⊢
  linear_combination hdzero

theorem fourNode_limit_linear_coeff_sum
    {lam : ι → ℝ} {S : Finset ι}
    {aE bE aO bO h : ℝ}
    (hfactor :
      twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO =
        fourNodeNodal lam S + Polynomial.C h) :
    aE + aO = (fourNodeNodal lam S).coeff 3 := by
  have h3 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hfactor
  have hexpand :
      twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO =
        Polynomial.X ^ 4 + Polynomial.C (aE + aO) * Polynomial.X ^ 3 +
          Polynomial.C (bE + bO + aE * aO) * Polynomial.X ^ 2 +
          Polynomial.C (aE * bO + bE * aO) * Polynomial.X +
          Polynomial.C (bE * bO) := by
    simp [twoStepLimitPolynomial]
    ring
  rw [hexpand] at h3
  simpa [Polynomial.coeff_mul_X_pow'] using h3

/-- Four injectively indexed resonant nodes exhaust the roots of the limiting
monic quartic.  This is the completeness input needed by the external-mode
classification; it uses no numerical root separation. -/
theorem fourNode_complete_resonant_support
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    {aE bE aO bO h : ℝ}
    (hprod : ∀ j ∈ S,
      twoStepLimitEval aE bE (lam j) *
        twoStepLimitEval aO bO (lam j) = h) :
    ∀ i,
      twoStepLimitEval aE bE (lam i) *
          twoStepLimitEval aO bO (lam i) = h →
        i ∈ S := by
  have hfactor := fourNode_limit_factorization hlam hS hprod
  intro i hi
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval (lam i)) hfactor
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    twoStepLimitPolynomial_eval] at heval
  have hRzero : (fourNodeNodal lam S).eval (lam i) = 0 := by
    linarith
  by_contra hiS
  apply Lagrange.eval_nodal_not_at_node (s := S) (v := lam) at hRzero
  · exact hRzero
  · intro j hj hij
    apply hiS
    rw [hlam hij]
    exact hj

/-- The coefficient formula for `L` with a prescribed limiting quadratic. -/
def fourNodeLimitTransportFactor (lam : ι → ℝ) (S : Finset ι)
    (x p₁ p₀ : ℝ) : ℝ :=
  p₁ ^ 2 - p₀ - ((fourNodeNodal lam S).coeff 3 + x) * p₁ +
    (fourNodeNodal lam S).coeff 2 +
      (fourNodeNodal lam S).coeff 3 * x + x ^ 2

theorem fourNodeLimitTransportFactor_eq_other_eval
    {lam : ι → ℝ} {S : Finset ι}
    {aE bE aO bO h x : ℝ}
    (hfactor :
      twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO =
        fourNodeNodal lam S + Polynomial.C h) :
    fourNodeLimitTransportFactor lam S x aO bO =
      twoStepLimitEval aE bE x := by
  have h3 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 3) hfactor
  have h2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hfactor
  have hexpand :
      twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO =
        Polynomial.X ^ 4 + Polynomial.C (aE + aO) * Polynomial.X ^ 3 +
          Polynomial.C (bE + bO + aE * aO) * Polynomial.X ^ 2 +
          Polynomial.C (aE * bO + bE * aO) * Polynomial.X +
          Polynomial.C (bE * bO) := by
    simp [twoStepLimitPolynomial]
    ring
  rw [hexpand] at h3 h2
  simp [Polynomial.coeff_mul_X_pow'] at h3 h2
  dsimp [fourNodeLimitTransportFactor, twoStepLimitEval]
  rw [← h3, ← h2]
  ring

/-- Compactness upgrades the nonvanishing and common sign of a limiting
transport factor to eventual positivity of two moving transport factors. -/
theorem eventually_fourNodeTransportFactor_product_pos
    {lam : ι → ℝ} {S : Finset ι} {K : Set ℝ}
    {a b p₁ p₀ : ℕ → ℝ} {p₁Star p₀Star : ℝ}
    (hK : IsCompact K)
    (ha : ∀ᶠ n in atTop, a n ∈ K)
    (hb : ∀ᶠ n in atTop, b n ∈ K)
    (hp₁ : Tendsto p₁ atTop (nhds p₁Star))
    (hp₀ : Tendsto p₀ atTop (nhds p₀Star))
    (hsign : ∀ x ∈ K, ∀ y ∈ K,
      0 < fourNodeLimitTransportFactor lam S x p₁Star p₀Star *
        fourNodeLimitTransportFactor lam S y p₁Star p₀Star) :
    ∀ᶠ n in atTop,
      0 < fourNodeLimitTransportFactor lam S (a n) (p₁ n) (p₀ n) *
        fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n) := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      ¬ 0 < fourNodeLimitTransportFactor lam S (a n) (p₁ n) (p₀ n) *
        fourNodeLimitTransportFactor lam S (b n) (p₁ n) (p₀ n) :=
    not_eventually.mp hnot
  have hfreq' := (hfreq.and_eventually ha).and_eventually hb
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨z, hz, ψ, hψ, hzlim⟩ := (hK.prod hK).tendsto_subseq
    (x := fun n ↦ (a (φ n), b (φ n)))
      (fun n ↦ ⟨(hbad n).1.2, (hbad n).2⟩)
  rcases z with ⟨x, y⟩
  have hindex : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hxa : Tendsto (fun n ↦ a ((φ ∘ ψ) n)) atTop (nhds x) := by
    have ht := (continuous_fst.tendsto (x, y)).comp hzlim
    simpa [Function.comp_def] using ht
  have hyb : Tendsto (fun n ↦ b ((φ ∘ ψ) n)) atTop (nhds y) := by
    have ht := (continuous_snd.tendsto (x, y)).comp hzlim
    simpa [Function.comp_def] using ht
  have hp₁' : Tendsto (fun n ↦ p₁ ((φ ∘ ψ) n)) atTop (nhds p₁Star) :=
    hp₁.comp hindex.tendsto_atTop
  have hp₀' : Tendsto (fun n ↦ p₀ ((φ ∘ ψ) n)) atTop (nhds p₀Star) :=
    hp₀.comp hindex.tendsto_atTop
  have hLa : Tendsto
      (fun n ↦ fourNodeLimitTransportFactor lam S
        (a ((φ ∘ ψ) n)) (p₁ ((φ ∘ ψ) n)) (p₀ ((φ ∘ ψ) n)))
      atTop (nhds (fourNodeLimitTransportFactor lam S x p₁Star p₀Star)) := by
    dsimp [fourNodeLimitTransportFactor]
    exact (((((hp₁'.pow 2).sub hp₀').sub
      (((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
          (nhds ((fourNodeNodal lam S).coeff 3))).add hxa).mul hp₁')).add
        (tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 2) atTop
          (nhds ((fourNodeNodal lam S).coeff 2)))).add
      ((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
          (nhds ((fourNodeNodal lam S).coeff 3))).mul hxa)).add (hxa.pow 2)
  have hLb : Tendsto
      (fun n ↦ fourNodeLimitTransportFactor lam S
        (b ((φ ∘ ψ) n)) (p₁ ((φ ∘ ψ) n)) (p₀ ((φ ∘ ψ) n)))
      atTop (nhds (fourNodeLimitTransportFactor lam S y p₁Star p₀Star)) := by
    dsimp [fourNodeLimitTransportFactor]
    exact (((((hp₁'.pow 2).sub hp₀').sub
      (((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
          (nhds ((fourNodeNodal lam S).coeff 3))).add hyb).mul hp₁')).add
        (tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 2) atTop
          (nhds ((fourNodeNodal lam S).coeff 2)))).add
      ((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ (fourNodeNodal lam S).coeff 3) atTop
          (nhds ((fourNodeNodal lam S).coeff 3))).mul hyb)).add (hyb.pow 2)
  have hmul := hLa.mul hLb
  have hnonpos :
      fourNodeLimitTransportFactor lam S x p₁Star p₀Star *
          fourNodeLimitTransportFactor lam S y p₁Star p₀Star ≤ 0 := by
    apply le_of_tendsto hmul
    exact Eventually.of_forall fun n ↦ le_of_not_gt (hbad (ψ n)).1.1
  exact (not_lt_of_ge hnonpos) (hsign x hz.1 y hz.2)

end

end ProofProject
