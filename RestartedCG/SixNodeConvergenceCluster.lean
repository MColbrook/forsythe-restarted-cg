module

public import RestartedCG.SixNodeConvergenceOrbitStatement
public import RestartedCG.SixNodeOuterLogCancellation
public import RestartedCG.SixNodeCubicFactor
public import RestartedCG.SixNodeGeometry
public import RestartedCG.SixNodeRootTracking
public import RestartedCG.ExteriorDualSignWindows
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimits
public import RestartedCG.SixNodeEndpoint

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

theorem sixNodeNodalImage (e : Fin 6 → ℝ) (he : StrictMono e) :
    Lagrange.nodal (Finset.univ.image e) id = Lagrange.nodal Finset.univ e := by
  classical
  rw [Lagrange.nodal, Lagrange.nodal, Finset.prod_image (fun _ _ _ _ h ↦ he.injective h)]
  rfl

theorem sixNodePrimalLimitProduct (e : Fin 6 → ℝ) (Pe Po : ℝ[X]) (h : ℝ)
    (hD : Pe * Po - C h = Lagrange.nodal (Finset.univ.image e) id)
    (x : ℝ) (hx : x ∈ Finset.univ.image e) : Pe.eval x * Po.eval x = h := by
  have hd := congrArg (Polynomial.eval x) hD
  simp only [eval_sub, eval_mul, eval_C] at hd
  have hz : (Lagrange.nodal (Finset.univ.image e) id).eval x = 0 :=
    Lagrange.eval_nodal_at_node (v := id) hx
  linarith only [hd, hz]

set_option maxHeartbeats 3000000 in
theorem sixNodeSpectralClusterAlternatives : SixNodeSpectralClusterAlternatives := by
  classical
  intro e A w ν P K Pe Po H h C data N ρ σ hLoc hRoot u φ hφ hu
  let J := Finset.univ.image e
  let S := J ∪ A
  let D := Lagrange.nodal J id
  let D₀ := Lagrange.nodal Finset.univ e
  let q (n : ℕ) := P n * P (n + 1)
  let Q := Pe * Po
  have he := data.ordered
  have hh := data.energy_pos
  have hH := data.energy_bounds
  have hNode (i : Fin 6) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hsNode (i : Fin 6) : e i ∈ S := Finset.mem_union_left A (hNode i)
  have hd : 2 < J.card := by
    simp only [J, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
    decide
  have hDEq : D = D₀ := sixNodeNodalImage e he
  have hProd (x : ℝ) (hx : x ∈ J) : Pe.eval x * Po.eval x = h :=
    sixNodePrimalLimitProduct e Pe Po h data.product_identity x hx
  let f (n : ℕ) := N + φ n
  have hf : StrictMono f := fun _ _ h ↦ Nat.add_lt_add_left (hφ h) N
  obtain ⟨ψ, W, R, b, hψ, hb, hParity, hW, hW0, hR, hCoeff, hCoeff', hRec⟩ :=
    finiteDualPointwiseCommonSubsequenceLimits J A 2 id w P K Pe Po H h data.disjoint
      hd (fun _ _ _ _ h ↦ h) hh (fun n ↦ (hH n).1.ne') data.degree_dual
      (fun n x hx ↦ ⟨(data.primal_weights n x hx).1.le, (data.primal_weights n x hx).2⟩)
      data.nodal_recovery data.primal_update data.energy_limit data.even_primal data.odd_primal
      data.external_decay hProd f hf
  let p : ℝ[X] := if b = 0 then Pe else Po
  have hp : p = Pe ∨ p = Po := by
    by_cases hb₀ : b = 0
    · exact Or.inl (if_pos hb₀)
    · exact Or.inr (if_neg hb₀)
  obtain ⟨hpMonic, T, v, hTJ, hT, hv, hMom⟩ := data.limiting_cubics p hp
  have hDNeg (x : ℝ) (hx : p.IsRoot x) : D.eval x < 0 := by
    have hEq := congrArg (Polynomial.eval x) data.product_identity
    simp only [eval_sub, eval_mul, eval_C] at hEq
    rcases hp with hpe | hpo
    · rw [hpe] at hx
      rw [show Pe.eval x = 0 from hx, zero_mul, zero_sub] at hEq
      linarith only [hh, hEq]
    · rw [hpo] at hx
      rw [show Po.eval x = 0 from hx, mul_zero, zero_sub] at hEq
      linarith only [hh, hEq]
  obtain ⟨x, hx, y, hy, z, hz, hFactor⟩ :=
    sixNodeCubicFactor e p T v he hTJ hT hpMonic hv hMom hDNeg
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    sixNodeQuadraticSigns e p R W h x y z he hx hy hz hFactor hh (fun x _ ↦ hW0 x) hRec
  have h12 := he (show (1 : Fin 6) < 2 from by decide)
  have h23 := he (show (2 : Fin 6) < 3 from by decide)
  have h34 := he (show (3 : Fin 6) < 4 from by decide)
  obtain ⟨a, ha, c, hc, hRF⟩ :=
    sixNodeLimitQuadraticRoots R (e 1) (e 2) (e 3) (e 4) hR h12 h23 h34 h₁ h₂ h₃ h₄
  let G := Lagrange.nodal A id * (X - Polynomial.C a) * (X - Polynomial.C c)
  have hG : G.natDegree ≤ A.card + 2 := by
    have hN : IsMonicOfDegree (Lagrange.nodal A id) A.card :=
      ⟨Lagrange.natDegree_nodal, Lagrange.nodal_monic⟩
    have hL (s : ℝ) : IsMonicOfDegree (X - Polynomial.C s) 1 :=
      ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
    exact ((hN.mul (hL a)).mul (hL c)).natDegree_eq.le
  have hK (j : ℕ) : Tendsto (fun n ↦ (K (f (ψ n))).coeff j) atTop (𝓝 (G.coeff j)) := by
    simpa only [G, hRF, ← mul_assoc] using hCoeff j
  have huR : Tendsto (fun n ↦ ρ (φ (ψ n))) atTop (𝓝 u.1) :=
    continuous_fst.continuousAt.tendsto.comp (hu.comp hψ.tendsto_atTop)
  have huS : Tendsto (fun n ↦ σ (φ (ψ n))) atTop (𝓝 u.2) :=
    continuous_snd.continuousAt.tendsto.comp (hu.comp hψ.tendsto_atTop)
  have hu₁L : u.1 ∈ Set.Icc (e 1) (e 2) :=
    isClosed_Icc.mem_of_tendsto huR (Eventually.of_forall fun n ↦ (hLoc (φ (ψ n))).1)
  have hu₂L : u.2 ∈ Set.Icc (e 3) (e 4) :=
    isClosed_Icc.mem_of_tendsto huS (Eventually.of_forall fun n ↦ (hLoc (φ (ψ n))).2)
  have hu₁ : G.IsRoot u.1 := boundedDegreeRootLimit (A.card + 2) _ G _ u.1
    (fun n ↦ (data.degree_dual _).natDegree_eq.le) hG hK huR
    (Eventually.of_forall fun n ↦ (hRoot (φ (ψ n))).1)
  have hu₂ : G.IsRoot u.2 := boundedDegreeRootLimit (A.card + 2) _ G _ u.2
    (fun n ↦ (data.degree_dual _).natDegree_eq.le) hG hK huS
    (Eventually.of_forall fun n ↦ (hRoot (φ (ψ n))).2)
  have hOutside (g : ℝ) (hg : g ∈ A) :
      g ∉ Set.Icc (e 1) (e 2) ∧ g ∉ Set.Icc (e 3) (e 4) := by
    have hNeg : D.eval g < 0 := by rw [data.external_value g hg]; linarith only [hh]
    rcases sixNodeNegativeNodalGaps e g he hNeg with h | h | h
    · exact ⟨fun hg ↦ h.2.not_ge hg.1, fun hg ↦ (h.2.trans (h12.trans h23)).not_ge hg.1⟩
    · exact ⟨fun hg ↦ h.1.not_ge hg.2, fun hg ↦ h.2.not_ge hg.1⟩
    · exact ⟨fun hg ↦ (h23.trans (h34.trans h.1)).not_ge hg.2, fun hg ↦ h.1.not_ge hg.2⟩
  obtain ⟨hUniq₁, hUniq₂⟩ :=
    sixNodeGapLimitUniqueness A (e 1) (e 2) (e 3) (e 4) a c h23 ha hc hOutside
  have hau : u.1 = a := (hUniq₁ _ hu₁L).mp hu₁
  have hcu : u.2 = c := (hUniq₂ _ hu₂L).mp hu₂
  have hDne (i : Fin 6) : D₀.derivative.eval (e i) ≠ 0 := by
    change (Lagrange.nodal Finset.univ e).derivative.eval (e i) ≠ 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
    exact Lagrange.eval_nodal_not_at_node fun j hj h ↦
      (Finset.mem_erase.mp hj).1 (he.injective h.symm)
  have hpne (i : Fin 6) : p.eval (e i) ≠ 0 := by
    have heq := hProd (e i) (hNode i)
    intro hz
    rcases hp with hpe | hpo
    · rw [hpe] at hz
      rw [hz, zero_mul] at heq
      exact hh.ne' heq.symm
    · rw [hpo] at hz
      rw [hz, mul_zero] at heq
      exact hh.ne' heq.symm
  have hRecover (i : Fin 6) : W (e i) =
      h * ((e i - a) * (e i - c)) / (D₀.derivative.eval (e i) * p.eval (e i)) := by
    have hr := hRec (e i) (hNode i)
    change W (e i) * p.eval (e i) = h * R.eval (e i) / D.derivative.eval (e i) at hr
    rw [hDEq] at hr
    apply (eq_div_iff (mul_ne_zero (hDne i) (hpne i))).mpr
    calc
      _ = (W (e i) * p.eval (e i)) * D₀.derivative.eval (e i) := by ring
      _ = h * R.eval (e i) := (eq_div_iff (hDne i)).mp hr
      _ = _ := by rw [hRF]; simp only [eval_mul, eval_sub, eval_X, eval_C]
  obtain ⟨hA₁, hA₂, hA₃, hA₄⟩ :=
    sixNodeEndpoint e (fun i ↦ W (e i)) D₀ p h a c he hh ha.1 ha.2 hc.1 hc.2
      (fun i ↦ mul_ne_zero (hDne i) (hpne i)) hRecover
  let ψ' (n : ℕ) := f (ψ n) / 2
  have hIndex (n : ℕ) : f (ψ n) = 2 * ψ' n + b := by
    simpa only [ψ', hParity] using (Nat.div_add_mod (f (ψ n)) 2).symm
  have hψ' : StrictMono ψ' := by
    intro i j hij
    have h := hf (hψ hij)
    rw [hIndex i, hIndex j] at h
    omega
  have hLimW (i : Fin 6) : Tendsto (fun n ↦ w (2 * ψ' n + b) (e i)) atTop (𝓝 (W (e i))) := by
    simpa only [hIndex] using hW (e i) (hsNode i)
  have hLog (g : ℝ) (hg : g ∈ A) :
      ((e 0 < g ∧ g < e 1) → W (e 2) = 0 ∨ W (e 4) = 0) ∧
        ((e 4 < g ∧ g < e 5) → W (e 1) = 0 ∨ W (e 3) = 0) := by
    have hgS : g ∈ S := Finset.mem_union_right J hg
    have hgneq (i : Fin 6) : g ≠ e i :=
      fun h ↦ (Finset.disjoint_left.mp data.disjoint (hNode i)) (h ▸ hg)
    have hgD : D₀.eval g < 0 := by
      rw [← hDEq, data.external_value g hg]
      linarith only [hh]
    have hQg : Q.eval g = -h := by
      have hEq := congrArg (Polynomial.eval g) data.product_identity
      simp only [eval_sub, eval_C, data.external_value g hg] at hEq
      dsimp only [Q]
      linarith only [hEq]
    have hInS (x : ℝ) (hx : x = g ∨ x ∈ Set.range e) : x ∈ S := by
      rcases hx with rfl | ⟨i, rfl⟩
      · exact hgS
      · exact hsNode i
    have hUpd (n : ℕ) (x : ℝ) (hx : x ∈ S) :
        w (n + 2) x = w n x * ((q n).eval x / √(H n * H (n + 1))) ^ 2 := by
      rw [show n + 2 = (n + 1) + 1 by omega, data.primal_update (n + 1) x hx,
        data.primal_update n x hx]
      simp only [q, eval_mul, div_pow, Real.sq_sqrt (mul_nonneg (hH n).1.le (hH (n + 1)).1.le)]
      field_simp [(hH n).1.ne', (hH (n + 1)).1.ne']
    exact (sixNodeOuterLogCancellation e g w W q Q H h C ψ' b he hgneq hgD hh data.error_const
      (fun i ↦ by simpa only [Q, eval_mul] using hProd _ (hNode i)) hQg hH data.energy_limit
      (fun n x hx ↦ data.primal_weights n x (hInS x hx)) (fun n x hx ↦ hUpd n x (hInS x hx))
      data.degree_error (fun n x hx ↦ data.eval_error n x (hInS x hx))
      hψ' hLimW (data.external_decay g hg)).2
  constructor
  · rintro ⟨g, hg, hgL⟩
    rcases (hLog g hg).1 hgL with h | h
    · exact Or.inl (hau.trans (hA₂.mp h))
    · exact Or.inr (hcu.trans (hA₄.mp h))
  · rintro ⟨g, hg, hgR⟩
    rcases (hLog g hg).2 hgR with h | h
    · exact Or.inl (hau.trans (hA₁.mp h))
    · exact Or.inr (hcu.trans (hA₃.mp h))

end RestartedCG
