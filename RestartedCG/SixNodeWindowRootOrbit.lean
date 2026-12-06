module

public import RestartedCG.SixNodeWindowRootOrbitStatement
public import RestartedCG.SixNodeRootTracking
public import RestartedCG.DualRootIsolation
public import RestartedCG.ExteriorDualSignWindows

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

private theorem nodalQuadratic_degree (A : Finset ℝ) (ρ σ : ℝ) :
    (Lagrange.nodal A id * (X - C ρ) * (X - C σ)).natDegree ≤ A.card + 2 := by
  have hf : IsMonicOfDegree (Lagrange.nodal A id) A.card :=
    ⟨Lagrange.natDegree_nodal, Lagrange.nodal_monic⟩
  have h₁ (u : ℝ) : IsMonicOfDegree (X - C u) 1 :=
    ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
  exact ((hf.mul (h₁ ρ)).mul (h₁ σ)).natDegree_eq.le

private theorem nodalQuadratic_isRoot_iff (A : Finset ℝ) (ρ σ x : ℝ) :
    (Lagrange.nodal A id * (X - C ρ) * (X - C σ)).IsRoot x ↔
      x ∈ A ∨ x = ρ ∨ x = σ := by
  classical
  have hzero : (Lagrange.nodal A id).eval x = 0 ↔ x ∈ A := by
    rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, hi, he⟩
      have hz : x = i := sub_eq_zero.mp he
      simpa only [hz] using hi
    · exact fun hx ↦ ⟨x, hx, sub_self _⟩
  unfold Polynomial.IsRoot
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, hzero, or_assoc]

set_option maxHeartbeats 2000000 in
theorem sixNodeWindowRootOrbit : SixNodeWindowRootOrbit := by
  classical
  intro A p a b c d l r I L U hab hbc hcd hp hwidth hnear haway hsep hmid hsub
  have hBound (n : ℕ) : (p n).natDegree ≤ A.card + 2 := (hp n).natDegree_eq.le
  have hExterior := exteriorDualSignWindows A p a b c d l r hBound hwidth hnear haway
    (fun φ hφ ↦ by
      obtain ⟨ψ, ρ, σ, hψ, hρ, hσ, h, _⟩ := hsub φ hφ
      exact ⟨ψ, ρ, σ, hψ, hρ, hσ, h⟩)
  obtain ⟨N, hTail⟩ := eventually_atTop.mp (hmid.and hExterior)
  let p' := fun n ↦ p (N + n)
  let W : Finset I := Finset.univ
  have hCard : W.card = A.card + 2 := by
    simp only [W, Finset.card_univ, I, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hL (i : I) : L i < U i := by
    rcases i with i | j
    · fin_cases i
      · exact hab
      · exact hcd
    · exact (hwidth j j.property).1.trans (hwidth j j.property).2
  have hSigns (n : ℕ) (i : I) : (p' n).eval (L i) * (p' n).eval (U i) < 0 := by
    have h := hTail (N + n) (Nat.le_add_right N n)
    rcases i with i | j
    · fin_cases i
      · exact h.1.1
      · exact h.1.2
    · exact h.2 j j.property
  have hRoots (n : ℕ) := polynomialSignWindowIsolation W L U (p' n)
    (fun i _ ↦ hL i) (fun _ _ _ _ hij ↦ hsep hij)
    (hCard.symm ▸ hp (N + n)) (fun i _ ↦ hSigns n i)
  choose t hLoc hProd hUniq using hRoots
  have hsub' (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (ρ σ : ℝ),
        let Q := Lagrange.nodal A id * (X - C ρ) * (X - C σ)
        StrictMono ψ ∧ ρ ∈ Set.Icc a b ∧ σ ∈ Set.Icc c d ∧
        (∀ j, Tendsto (fun n ↦ (p' (φ (ψ n))).coeff j) atTop (𝓝 (Q.coeff j))) ∧
        (∀ j, Tendsto (fun n ↦ (p' (φ (ψ n) + 1)).coeff j) atTop (𝓝 (Q.coeff j))) := by
    have hShift : StrictMono (fun n ↦ N + φ n) := fun _ _ hs ↦ Nat.add_lt_add_left (hφ hs) N
    simpa only [p', Nat.add_assoc] using hsub (fun n ↦ N + φ n) hShift
  refine ⟨N, t, (fun n i ↦ hLoc n i (Finset.mem_univ _)), hProd,
    (fun n i x hx ↦ hUniq n i (Finset.mem_univ _) x hx), ?_, ?_⟩
  · intro g
    let v := fun n ↦ t n (Sum.inr g)
    have hv (n : ℕ) : v n ∈ Set.Icc (l g) (r g) ∧ (p' n).IsRoot (v n) :=
      let k := hLoc n (Sum.inr g) (Finset.mem_univ _)
      ⟨⟨k.1.1.le, k.1.2.le⟩, k.2⟩
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    by_contra! h
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr h)
    obtain ⟨ψ, ρ, σ, hψ, hρ, hσ, hc, _⟩ := hsub' φ hφ
    let Q := Lagrange.nodal A id * (X - C ρ) * (X - C σ)
    obtain ⟨z, hz, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := v ∘ φ ∘ ψ)
      (fun n ↦ (hv (φ (ψ n))).1)
    have hz' : Q.IsRoot z :=
      boundedDegreeRootLimit (A.card + 2) _ Q _ z (fun n ↦ hBound _) (nodalQuadratic_degree A ρ σ)
        (fun j ↦ (hc j).comp hχ.tendsto_atTop) hlim (Eventually.of_forall fun n ↦
          (hv (φ (ψ (χ n)))).2)
    have he : z = (g : ℝ) := by
      rcases (nodalQuadratic_isRoot_iff A ρ σ z).mp hz' with hzA | hr | hs
      · by_contra! hn
        rcases hnear g g.property z hzA hn with hh | hh
        · exact hh.not_ge hz.1
        · exact hh.not_ge hz.2
      · rcases (haway g g.property).1 with hR | hL
        · exact ((hz.2.trans_lt (hR.trans_le hρ.1)).ne hr).elim
        · exact ((hρ.2.trans_lt (hL.trans_le hz.1)).ne hr.symm).elim
      · rcases (haway g g.property).2 with hR | hL
        · exact ((hz.2.trans_lt (hR.trans_le hσ.1)).ne hs).elim
        · exact ((hσ.2.trans_lt (hL.trans_le hz.1)).ne hs.symm).elim
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (he ▸ hlim) ε hε
    exact (hbad (ψ (χ m))).not_gt (hm m le_rfl)
  · have hOutside (g : ℝ) (hg : g ∈ A) : g ∉ Set.Icc a b ∧ g ∉ Set.Icc c d := by
      obtain ⟨h₁, h₂⟩ := haway g hg
      obtain ⟨hl, hr⟩ := hwidth g hg
      refine ⟨?_, ?_⟩
      · rintro ⟨hla, hrb⟩
        exact h₁.elim (fun hn ↦ (hr.trans hn).not_ge hla)
          (fun hn ↦ (hn.trans hl).not_ge hrb)
      · rintro ⟨hlc, hrd⟩
        exact h₂.elim (fun hn ↦ (hr.trans hn).not_ge hlc)
          (fun hn ↦ (hn.trans hl).not_ge hrd)
    intro i
    apply adjacentRootIncrements p' (fun n ↦ t n (Sum.inl i)) (A.card + 2)
      (L (Sum.inl i)) (U (Sum.inl i)) (fun n ↦ hBound (N + n))
    · intro n
      have h := (hLoc n (Sum.inl i) (Finset.mem_univ _)).1
      exact ⟨h.1.le, h.2.le⟩
    · exact fun n ↦ (hLoc n (Sum.inl i) (Finset.mem_univ _)).2
    · intro φ hφ
      obtain ⟨ψ, ρ, σ, hψ, hρ, hσ, h₁, h₂⟩ := hsub' φ hφ
      refine ⟨ψ, _, hψ, nodalQuadratic_degree A ρ σ, h₁, h₂, ?_⟩
      obtain ⟨hU₁, hU₂⟩ := sixNodeGapLimitUniqueness A a b c d ρ σ hbc hρ hσ hOutside
      intro s hs t ht hS hT
      fin_cases i
      · exact ((hU₁ s hs).mp hS).trans ((hU₁ t ht).mp hT).symm
      · exact ((hU₂ s hs).mp hS).trans ((hU₂ t ht).mp hT).symm

end RestartedCG
