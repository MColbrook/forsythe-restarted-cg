module
public import RestartedCG.SixNodeConvergenceOrbit
/-! # Convergence of the two interior dual zeros

The root and transport argument is adapted from the repository proof
`RestartedCG.sixNodeConvergenceOrbit`. The hypotheses here are the
quantities shared by its monic residual problem and the reciprocal
Hermitian minimal-residual iteration.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

set_option maxHeartbeats 4000000 in
theorem six_interior_convergence (e : Fin 6 → ℝ) (A : Finset ℝ) (K : ℕ → ℝ[X])
    (ν : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (he : StrictMono e) :
    let J := Finset.univ.image e
    let S := J∪A
    let d := A.card+2
    let left := ∃ g∈A, g∈Set.Ioo (e 0) (e 1)
    let right := ∃ g∈A, g∈Set.Ioo (e 4) (e 5)
    Disjoint J A →
    (∀ g∈A, g∈Set.Ioo (e 0) (e 1) ∨ g∈Set.Ioo (e 2) (e 3) ∨ g∈Set.Ioo (e 4) (e 5)) →
    (∀ n, 0<H n) → (∀ n, (K n).IsMonicOfDegree d) →
    (∀ n x, x∈S → 0 < ν n x) → (∀ n x, x∈S → (K n).eval x ≠ 0) →
    (∀ n (q : ℝ[X]), q.natDegree < d → (∑ x∈S, ν n x*(K n*q).eval x)=0) →
    (∀ n x, x∈S → ν (n+2) x*((K (n+1)).eval x)^2=H n/H (n+1)*(ν n x*((K n).eval x)^2)) →
    (∀ x∈J, Tendsto (fun n => (K (n+1)).eval x/(K n).eval x) atTop (𝓝 1)) →
    (∀ᶠ n in atTop, (K n).eval (e 1)*(K n).eval (e 2)<0 ∧ (K n).eval (e 3)*(K n).eval (e 4)<0) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (ρ σ : ℝ),
      let Q := Lagrange.nodal A id*(X-C ρ)*(X-C σ)
      StrictMono ψ ∧ ρ∈Set.Icc (e 1) (e 2) ∧ σ∈Set.Icc (e 3) (e 4) ∧
      (∀ j, Tendsto (fun n => (K (φ (ψ n))).coeff j) atTop (𝓝 (Q.coeff j))) ∧
      (∀ j, Tendsto (fun n => (K (φ (ψ n)+1)).coeff j) atTop (𝓝 (Q.coeff j)))) →
    (∀ (N : ℕ) (ρ σ : ℕ → ℝ),
      (∀ n, ρ n ∈ Set.Icc (e 1) (e 2) ∧ σ n ∈ Set.Icc (e 3) (e 4)) →
      (∀ n, (K (N+n)).IsRoot (ρ n) ∧ (K (N+n)).IsRoot (σ n)) →
      ∀ (u : ℝ×ℝ) (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n => (ρ (φ n),σ (φ n))) atTop (𝓝 u) →
      (left → u.1 = e 2 ∨ u.2 = e 4) ∧ (right → u.1 = e 1 ∨ u.2 = e 3)) →
    ∃ G : ℝ[X], ∀ z, Tendsto (fun n => (K n).eval z) atTop (𝓝 (G.eval z)) := by
  intro J S d left right hDis hExternal hH hmon hν hKne horth hupdate hRatio hsign hPairLimit hEndpoints
  let DA := Lagrange.nodal A id
  have hNode (i : Fin 6) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hS (i : Fin 6) : e i ∈ S := Finset.mem_union_left A (hNode i)
  have hJcard : J.card = 6 := by
    simp only [J, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  have hd : d < S.card := by
    change A.card + 2 < (J ∪ A).card
    rw [Finset.card_union_of_disjoint hDis, hJcard]
    omega
  have h12 := he (show (1 : Fin 6) < 2 from by decide)
  have h23 := he (show (2 : Fin 6) < 3 from by decide)
  have h34 := he (show (3 : Fin 6) < 4 from by decide)
  have hFullGaps (x : ℝ) (hx : x ∈ S) :
      (x ≤ e 1 ∨ e 2 ≤ x) ∧ (x ≤ e 3 ∨ e 4 ≤ x) := by
    rcases Finset.mem_union.mp hx with hj | ha
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
      constructor
      · by_cases hj : j.val ≤ 1
        · exact Or.inl (he.monotone hj)
        · exact Or.inr (he.monotone (show (2 : Fin 6).val ≤ j.val from by omega))
      · by_cases hj : j.val ≤ 3
        · exact Or.inl (he.monotone hj)
        · exact Or.inr (he.monotone (show (4 : Fin 6).val ≤ j.val from by omega))
    · rcases hExternal x ha with h | h | h
      · exact ⟨Or.inl h.2.le, Or.inl ((h.2.trans (h12.trans h23)).le)⟩
      · exact ⟨Or.inr h.1.le, Or.inl h.2.le⟩
      · exact ⟨Or.inr ((h23.trans (h34.trans h.1)).le), Or.inr h.1.le⟩
  have hAway (g : ℝ) (hg : g∈A) : g∉Set.Icc (e 1) (e 2) ∧ g∉Set.Icc (e 3) (e 4) := by
    rcases hExternal g hg with h | h | h
    · exact ⟨fun h' => h.2.not_ge h'.1,fun h' => (h.2.trans (h12.trans h23)).not_ge h'.1⟩
    · exact ⟨fun h' => h.1.not_ge h'.2,fun h' => h.2.not_ge h'.1⟩
    · exact ⟨fun h' => (h23.trans (h34.trans h.1)).not_ge h'.2,fun h' => h.1.not_ge h'.2⟩
  obtain ⟨l,r,hlr,hother,hAway',hPairwise⟩ := finiteExteriorWindows A (e 1) (e 2) (e 3) (e 4) h12 h23 h34 hAway
  obtain ⟨N,t,hLoc,hFact,_,hExt,hInc⟩ := sixNodeWindowRootOrbit A K (e 1) (e 2) (e 3) (e 4) l r h12 h23 h34
    hmon hlr hother hAway' hPairwise hsign hPairLimit
  let ρ (n : ℕ) := t n (Sum.inl 0)
  let σ (n : ℕ) := t n (Sum.inl 1)
  let K' (n : ℕ) := K (N + n)
  let ν' (n : ℕ) := ν (N + n)
  let C' (n : ℕ) := H (N + n) / H (N + n + 1)
  have hρ (n : ℕ) : ρ n ∈ Set.Ioo (e 1) (e 2) ∧ (K' n).IsRoot (ρ n) := hLoc n (Sum.inl 0)
  have hσ (n : ℕ) : σ n ∈ Set.Ioo (e 3) (e 4) ∧ (K' n).IsRoot (σ n) := hLoc n (Sum.inl 1)
  have hRoots (n : ℕ) (x : ℝ) (hx : (K' n).IsRoot x) :
      ∃ i : Fin 2 ⊕ ↥A, x = t n i := by
    change (K (N + n)).eval x = 0 at hx
    rw [hFact n, eval_prod, Finset.prod_eq_zero_iff] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact ⟨i, sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using hi)⟩
  have hTrans (n : ℕ) (x : ℝ) (hx : x ∈ S) :
      ν' (n + 2) x * ((K' (n + 1)).eval x) ^ 2 =
        C' n * (ν' n x * ((K' n).eval x) ^ 2) := by
    simpa only [C', ν', K', Nat.add_assoc] using hupdate (N + n) x hx
  have hRatio' (x : ℝ) (hx : x ∈ J) :
      Tendsto (fun n ↦ (K' (n + 1)).eval x / (K' n).eval x) atTop (𝓝 1) := by
    have hShift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
      simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
    simpa only [K', Function.comp_def, Nat.add_assoc] using (hRatio x hx).comp hShift
  have hRhoMin (hL : ¬ left) : ∃ a, e 1 < a ∧ Tendsto ρ atTop (𝓝 a) := by
    have hExtR : ∀ᶠ n in atTop, ∀ g : ↥A, e 2 < t n (Sum.inr g) := by
      apply eventually_all.mpr
      intro g
      have hG : e 2 < (g : ℝ) := by
        rcases hExternal g g.property with hg | hg | hg
        · exact (hL ⟨g, g.property, hg⟩).elim
        · exact hg.1
        · exact h23.trans (h34.trans hg.1)
      exact (hExt g).eventually_const_lt hG
    have hMinTail : ∀ᶠ n in atTop, ρ n ∈ Set.Ioo (e 1) (e 2) ∧ (K' n).IsRoot (ρ n) ∧
        ∀ x, (K' n).IsRoot x → ρ n ≤ x := by
      filter_upwards [hExtR] with n hn
      refine ⟨(hρ n).1, (hρ n).2, fun x hx ↦ ?_⟩
      obtain ⟨i, rfl⟩ := hRoots n x hx
      rcases i with i | i
      · fin_cases i
        · exact le_rfl
        · exact ((hρ n).1.2.trans (h23.trans (hσ n).1.1)).le
      · exact ((hρ n).1.2.trans (hn i)).le
    exact dualExtremeLimitOnTail S K' ν' C' ρ d (e 1) (e 2) false hd (hS 1) (hS 2)
      (fun x hx ↦ (hFullGaps x hx).1) (fun n ↦ hmon (N + n))
      (fun n ↦ hν (N + n)) (fun n ↦ hKne (N + n))
      (fun n ↦ horth (N + n)) (fun n ↦ div_pos (hH _) (hH _))
      hTrans hMinTail (hRatio' _ (hNode 1))
  have hSigmaMax (hR : ¬ right) : ∃ b, b < e 4 ∧ Tendsto σ atTop (𝓝 b) := by
    have hExtR : ∀ᶠ n in atTop, ∀ g : ↥A, t n (Sum.inr g) < e 3 := by
      apply eventually_all.mpr
      intro g
      have hG : (g : ℝ) < e 3 := by
        rcases hExternal g g.property with hg | hg | hg
        · exact hg.2.trans (h12.trans h23)
        · exact hg.2
        · exact (hR ⟨g, g.property, hg⟩).elim
      exact (hExt g).eventually_lt_const hG
    have hMaxTail : ∀ᶠ n in atTop, σ n ∈ Set.Ioo (e 3) (e 4) ∧ (K' n).IsRoot (σ n) ∧
        ∀ x, (K' n).IsRoot x → x ≤ σ n := by
      filter_upwards [hExtR] with n hn
      refine ⟨(hσ n).1, (hσ n).2, fun x hx ↦ ?_⟩
      obtain ⟨i, rfl⟩ := hRoots n x hx
      rcases i with i | i
      · fin_cases i
        · exact ((hρ n).1.2.trans (h23.trans (hσ n).1.1)).le
        · exact le_rfl
      · exact ((hn i).trans (hσ n).1.1).le
    exact dualExtremeLimitOnTail S K' ν' C' σ d (e 3) (e 4) true hd (hS 3) (hS 4)
      (fun x hx ↦ (hFullGaps x hx).2) (fun n ↦ hmon (N + n))
      (fun n ↦ hν (N + n)) (fun n ↦ hKne (N + n))
      (fun n ↦ horth (N + n)) (fun n ↦ div_pos (hH _) (hH _))
      hTrans hMaxTail (hRatio' _ (hNode 4))
  have hBound (n : ℕ) : ρ n ∈ Set.Icc (e 1) (e 2) ∧ σ n ∈ Set.Icc (e 3) (e 4) :=
    ⟨⟨(hρ n).1.1.le, (hρ n).1.2.le⟩, ⟨(hσ n).1.1.le, (hσ n).1.2.le⟩⟩
  have hPairInc : Tendsto (fun n ↦ dist (ρ (n + 1), σ (n + 1)) (ρ n, σ n)) atTop (𝓝 0) := by
    have hIncR := (hInc 0).abs
    have hIncS := (hInc 1).abs
    simpa only [ρ, σ, Prod.dist_eq, Real.dist_eq, abs_zero, max_self] using hIncR.max hIncS
  obtain ⟨ρLim, σLim, hρlim, hσlim⟩ :=
    sixNodeRootCases (e 1) (e 2) (e 3) (e 4) ρ σ left right h12 h34 hBound hPairInc
      hRhoMin hSigmaMax (hEndpoints
        N ρ σ hBound (fun n ↦ ⟨(hρ n).2, (hσ n).2⟩))
  have hρMem : ρLim ∈ Set.Icc (e 1) (e 2) :=
    isClosed_Icc.mem_of_tendsto hρlim (Eventually.of_forall fun n ↦ (hBound n).1)
  have hσMem : σLim ∈ Set.Icc (e 3) (e 4) :=
    isClosed_Icc.mem_of_tendsto hσlim (Eventually.of_forall fun n ↦ (hBound n).2)
  let tLim : Fin 2 ⊕ ↥A → ℝ := Sum.elim (fun i ↦ if i = 0 then ρLim else σLim) Subtype.val
  have ht (i : Fin 2 ⊕ ↥A) : Tendsto (fun n ↦ t n i) atTop (𝓝 (tLim i)) := by
    rcases i with i | i
    · fin_cases i
      · exact hρlim
      · exact hσlim
    · exact hExt i
  let G := DA * (X - Polynomial.C ρLim) * (X - Polynomial.C σLim)
  have hEval (z : ℝ) : G.eval z = ∏ i, (z - tLim i) := by
    simp only [G, DA, eval_mul, eval_sub, eval_X, eval_C, Lagrange.eval_nodal, id_eq]
    rw [Fintype.prod_sum_type, Fin.prod_univ_two]
    simp only [tLim, Sum.elim_inl, Sum.elim_inr, if_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rw [← Finset.prod_coe_sort]
    ring
  have hKlim (z : ℝ) : Tendsto (fun n ↦ (K n).eval z) atTop (𝓝 (G.eval z)) := by
    have hTail : Tendsto (fun n ↦ (K (N + n)).eval z) atTop (𝓝 (G.eval z)) := by
      simp only [hFact, eval_prod, eval_sub, eval_X, eval_C, hEval]
      exact tendsto_finsetProd _ (fun i _ ↦ (tendsto_const_nhds (x := z)).sub (ht i))
    apply (tendsto_add_atTop_iff_nat (f := fun n ↦ (K n).eval z) N).mp
    simpa only [Nat.add_comm N] using hTail
  exact ⟨G,hKlim⟩

end ForsytheKrylov.Hermitian
