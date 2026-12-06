module

public import RestartedCG.SixNodeConvergenceCluster
public import RestartedCG.SixNodeDualRootFromOrbit
public import RestartedCG.SixNodeGeometry
public import RestartedCG.DualExtremeLimitOnTail
public import RestartedCG.SixNodeRootCases

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 4000000 in
theorem sixNodeConvergenceOrbit : SixNodeConvergenceOrbit := by
  classical
  intro e A w ν P K Pe Po H h C data
  let J := Finset.univ.image e
  let S := J ∪ A
  let D := Lagrange.nodal J id
  let DX := Lagrange.nodal S id
  let DA := Lagrange.nodal A id
  let d := A.card + 2
  let q (n : ℕ) := P n * P (n + 1)
  let Q := Pe * Po
  let left := ∃ g ∈ A, g ∈ Set.Ioo (e 0) (e 1)
  let right := ∃ g ∈ A, g ∈ Set.Ioo (e 4) (e 5)
  have he := data.ordered
  have hh := data.energy_pos
  have hH := data.energy_bounds
  have hNode (i : Fin 6) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hS (i : Fin 6) : e i ∈ S := Finset.mem_union_left A (hNode i)
  have hJcard : J.card = 6 := by
    simp only [J, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  have hd : d < S.card := by
    change A.card + 2 < (J ∪ A).card
    rw [Finset.card_union_of_disjoint data.disjoint, hJcard]
    omega
  have h12 := he (show (1 : Fin 6) < 2 from by decide)
  have h23 := he (show (2 : Fin 6) < 3 from by decide)
  have h34 := he (show (3 : Fin 6) < 4 from by decide)
  have hProd (x : ℝ) (hx : x ∈ J) : Pe.eval x * Po.eval x = h :=
    sixNodePrimalLimitProduct e Pe Po h data.product_identity x hx
  have hExternal (g : ℝ) (hg : g ∈ A) :
      g ∈ Set.Ioo (e 0) (e 1) ∨ g ∈ Set.Ioo (e 2) (e 3) ∨ g ∈ Set.Ioo (e 4) (e 5) :=
    sixNodeNegativeNodalGaps e g he (by rw [data.external_value g hg]; linarith only [hh])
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
  have hPne (n : ℕ) (x : ℝ) (hx : x ∈ S) : (P n).eval x ≠ 0 := by
    intro h0
    have h := data.primal_update n x hx
    rw [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at h
    exact (data.primal_weights (n + 1) x hx).1.ne' h
  have hKne (n : ℕ) (x : ℝ) (hx : x ∈ S) : (K n).eval x ≠ 0 := by
    intro h0
    have h := data.nodal_recovery n x hx
    rw [h0, mul_zero, zero_div] at h
    exact mul_ne_zero (data.primal_weights n x hx).1.ne' (hPne n x hx) h
  have hRatio (x : ℝ) (hx : x ∈ J) :
      Tendsto (fun n ↦ (K (n + 1)).eval x / (K n).eval x) atTop (𝓝 1) := by
    have hHx := Finset.mem_union_left A hx
    have hQx : Q.eval x = h := by simp only [Q, eval_mul, hProd x hx]
    have hE : Tendsto (fun n ↦ C * (h - H n)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using (tendsto_const_nhds (x := C)
        (f := (atTop : Filter ℕ))).mul ((tendsto_const_nhds (x := h)).sub data.energy_limit)
    have hq : Tendsto (fun n ↦ (q n).eval x) atTop (𝓝 h) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have herr := data.eval_error n x hHx
      change |(q n - Q).eval x| ≤ C * (h - H n) at herr
      rw [eval_sub, hQx] at herr
      have hne : 0 ≤ C * (h - H n) := mul_nonneg data.error_const (sub_nonneg.mpr (hH n).2)
      have hlast := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hne] at hlast
      exact herr.trans_lt hlast
    have hD := hq.div (data.energy_limit.comp (tendsto_add_atTop_nat 1)) hh.ne'
    rw [div_self hh.ne'] at hD
    apply hD.congr'
    exact Eventually.of_forall fun n ↦ by
      change (q n).eval x / H (n + 1) = (K (n + 1)).eval x / (K n).eval x
      rw [data.dual_update n x hHx]
      change (q n).eval x / H (n + 1) = ((q n).eval x * (K n).eval x / H (n + 1)) / (K n).eval x
      field_simp [hKne n x hHx, (hH (n + 1)).1.ne']
  obtain ⟨N, l, r, t, hLoc, hFact, hUniq, hExt, hInc⟩ :=
    sixNodeDualRootFromOrbit e A w P K Pe Po H h he data.disjoint hh data.product_identity
      data.external_value data.limiting_cubics (fun n ↦ ⟨(hH n).1, data.degree_dual n⟩)
      data.primal_weights data.nodal_recovery data.primal_update data.energy_limit
      data.even_primal data.odd_primal data.external_decay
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
    simpa only [C', ν', K', Nat.add_assoc] using data.weight_transport (N + n) x hx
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
      (fun x hx ↦ (hFullGaps x hx).1) (fun n ↦ data.degree_dual (N + n))
      (fun n ↦ data.dual_weights (N + n)) (fun n ↦ hKne (N + n))
      (fun n ↦ data.dual_orthogonal (N + n)) (fun n ↦ div_pos (hH _).1 (hH _).1)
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
      (fun x hx ↦ (hFullGaps x hx).2) (fun n ↦ data.degree_dual (N + n))
      (fun n ↦ data.dual_weights (N + n)) (fun n ↦ hKne (N + n))
      (fun n ↦ data.dual_orthogonal (N + n)) (fun n ↦ div_pos (hH _).1 (hH _).1)
      hTrans hMaxTail (hRatio' _ (hNode 4))
  have hBound (n : ℕ) : ρ n ∈ Set.Icc (e 1) (e 2) ∧ σ n ∈ Set.Icc (e 3) (e 4) :=
    ⟨⟨(hρ n).1.1.le, (hρ n).1.2.le⟩, ⟨(hσ n).1.1.le, (hσ n).1.2.le⟩⟩
  have hPairInc : Tendsto (fun n ↦ dist (ρ (n + 1), σ (n + 1)) (ρ n, σ n)) atTop (𝓝 0) := by
    have hIncR := (hInc 0).abs
    have hIncS := (hInc 1).abs
    simpa only [ρ, σ, Prod.dist_eq, Real.dist_eq, abs_zero, max_self] using hIncR.max hIncS
  obtain ⟨ρLim, σLim, hρlim, hσlim⟩ :=
    sixNodeRootCases (e 1) (e 2) (e 3) (e 4) ρ σ left right h12 h34 hBound hPairInc
      hRhoMin hSigmaMax (sixNodeSpectralClusterAlternatives e A w ν P K Pe Po H h C data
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
  let We (z : ℝ) := if z ∈ J then
    h * ((z - ρLim) * (z - σLim)) / (D.derivative.eval z * Pe.eval z) else 0
  let Wo (z : ℝ) := if z ∈ J then
    h * ((z - ρLim) * (z - σLim)) / (D.derivative.eval z * Po.eval z) else 0
  refine ⟨ρLim, σLim, We, Wo, hρMem, hσMem,
    ⟨N, ρ, σ, fun n ↦ ⟨(hρ n).1, (hσ n).1, (hρ n).2, (hσ n).2⟩, hρlim, hσlim⟩,
    hKlim, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzJ : z ∈ J
    · have hD₀ : D.eval z = 0 := Lagrange.eval_nodal_at_node (v := id) hzJ
      have hDA : DA.eval z ≠ 0 :=
        Lagrange.eval_nodal_not_at_node (v := id) fun x hx h ↦
          (Finset.disjoint_left.mp data.disjoint hzJ) (h.symm ▸ hx)
      have hD : D.derivative.eval z ≠ 0 := by
        change (Lagrange.nodal J id).derivative.eval (id z) ≠ 0
        rw [Lagrange.eval_nodal_derivative_eval_node_eq hzJ]
        exact Lagrange.eval_nodal_not_at_node fun x hx h ↦ (Finset.mem_erase.mp hx).1 h.symm
      have hDX : DX.derivative.eval z = D.derivative.eval z * DA.eval z := by
        have hFac : DX = D * DA := by
          change Lagrange.nodal (J ∪ A) id = Lagrange.nodal J id * Lagrange.nodal A id
          unfold Lagrange.nodal
          exact Finset.prod_union data.disjoint
        rw [hFac, derivative_mul]
        simp only [eval_add, eval_mul, hD₀, zero_mul, add_zero]
      have hPrE : Pe.eval z ≠ 0 := fun hz ↦ by have h := hProd z hzJ; rw [hz, zero_mul] at h; exact hh.ne' h.symm
      have hPrO : Po.eval z ≠ 0 := fun hz ↦ by have h := hProd z hzJ; rw [hz, mul_zero] at h; exact hh.ne' h.symm
      have hSame (u : ℕ → ℕ) (F : ℝ[X])
          (hu : Tendsto u atTop atTop) (hFne : F.eval z ≠ 0)
          (hF : Tendsto (fun n ↦ (P (u n)).eval z) atTop (𝓝 (F.eval z))) :
          Tendsto (fun n ↦ w (u n) z) atTop
            (𝓝 (h * ((z - ρLim) * (z - σLim)) / (D.derivative.eval z * F.eval z))) := by
        have hlim := (((data.energy_limit.comp hu).mul ((hKlim z).comp hu)).div_const
          (DX.derivative.eval z)).div hF hFne
        have hEq : (h * G.eval z / DX.derivative.eval z) / F.eval z =
            h * ((z - ρLim) * (z - σLim)) / (D.derivative.eval z * F.eval z) := by
          simp only [G, eval_mul, eval_sub, eval_X, eval_C, hDX]
          field_simp [hDA, hD, hFne]
        rw [← hEq]
        apply hlim.congr'
        exact Eventually.of_forall fun n ↦ (eq_div_iff (hPne (u n) z hz)).mpr
          (data.nodal_recovery (u n) z hz) |>.symm
      have hIndex (p : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + p) atTop atTop := by
        rw [tendsto_atTop]
        intro k
        exact (eventually_ge_atTop k).mono fun n h ↦ by omega
      constructor
      · simpa only [add_zero, We, if_pos hzJ] using
          (hSame (fun n ↦ 2 * n + 0) Pe (hIndex 0) hPrE (by simpa only [add_zero] using data.even_primal z hz))
      · simpa only [Wo, if_pos hzJ] using
          (hSame (fun n ↦ 2 * n + 1) Po (hIndex 1) hPrO (data.odd_primal z hz))
    · have hza := (Finset.mem_union.mp hz).resolve_left hzJ
      have hIndex (p : ℕ) : Tendsto (fun n : ℕ ↦ 2 * n + p) atTop atTop := by
        rw [tendsto_atTop]
        intro k
        exact (eventually_ge_atTop k).mono fun n h ↦ by omega
      constructor
      · simpa only [We, if_neg hzJ, add_zero, Function.comp_def] using (data.external_decay z hza).comp (hIndex 0)
      · simpa only [Wo, if_neg hzJ, Function.comp_def] using (data.external_decay z hza).comp (hIndex 1)
  · intro i
    simp only [We, Wo, if_pos (hNode i), show D = Lagrange.nodal Finset.univ e from sixNodeNodalImage e he, and_self]
  · intro g hg
    have hn : g ∉ J := fun h ↦ Finset.disjoint_left.mp data.disjoint h hg
    simp only [We, Wo, if_neg hn, and_self]

end RestartedCG
