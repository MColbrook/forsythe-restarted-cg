module

public import RestartedCG.SixNodeDualRootFromOrbitStatement
public import RestartedCG.SixNodeCubicFactor
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimits
public import RestartedCG.FiniteExteriorWindows
public import RestartedCG.SixNodeWindowRootOrbit
public import RestartedCG.SixNodeGeometry
public import RestartedCG.DualRootIsolation
public import RestartedCG.SixNodeRootTracking

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 3000000 in
theorem sixNodeDualRootFromOrbit : SixNodeDualRootFromOrbit := by
  classical
  intro e A w P K Pe Po H h J S D DX he hJA hh hD hExt hOrtho hHK hw hDual hUpd hH hPe hPo hAW
  have hNode (i : Fin 6) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have heS (i : Fin 6) : e i ∈ S := Finset.mem_union_left A (hNode i)
  have hPprod (x : ℝ) (hx : x ∈ J) : Pe.eval x * Po.eval x = h := by
    have hd := congrArg (Polynomial.eval x) hD
    simp only [eval_sub, eval_mul, eval_C] at hd
    have hz : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
    linarith only [hd, hz]
  have hRootNeg {p : ℝ[X]} (hp : p = Pe ∨ p = Po) {x : ℝ} (hx : p.IsRoot x) : D.eval x < 0 := by
    have hd := congrArg (Polynomial.eval x) hD
    simp only [eval_sub, eval_mul, eval_C] at hd
    rcases hp with hp | hp
    · rw [hp] at hx
      rw [show Pe.eval x = 0 from hx, zero_mul, zero_sub] at hd
      linarith only [hh, hd]
    · rw [hp] at hx
      rw [show Po.eval x = 0 from hx, mul_zero, zero_sub] at hd
      linarith only [hh, hd]
  have hCubic (p : ℝ[X]) (hp : p = Pe ∨ p = Po) :
      ∃ x ∈ Set.Ioo (e 0) (e 1), ∃ y ∈ Set.Ioo (e 2) (e 3),
        ∃ z ∈ Set.Ioo (e 4) (e 5), p = (X - C x) * (X - C y) * (X - C z) := by
    obtain ⟨hm, T, u, hTJ, hTk, hu, hMom⟩ := hOrtho p hp
    exact sixNodeCubicFactor e p T u he hTJ hTk hm hu hMom (fun _ hx ↦ hRootNeg hp hx)
  have h12 := he (show (1 : Fin 6) < 2 from by decide)
  have h23 := he (show (2 : Fin 6) < 3 from by decide)
  have h34 := he (show (3 : Fin 6) < 4 from by decide)
  have hExterior (g : ℝ) (hg : g ∈ A) :
      g ∈ Set.Ioo (e 0) (e 1) ∨ g ∈ Set.Ioo (e 2) (e 3) ∨ g ∈ Set.Ioo (e 4) (e 5) :=
    sixNodeNegativeNodalGaps e g he (by rw [hExt g hg]; linarith only [hh])
  have hAway (g : ℝ) (hg : g ∈ A) :
      g ∉ Set.Icc (e 1) (e 2) ∧ g ∉ Set.Icc (e 3) (e 4) := by
    rcases hExterior g hg with h | h | h
    · exact ⟨fun hg ↦ h.2.not_ge hg.1, fun hg ↦
        (h.2.trans (h12.trans h23)).not_ge hg.1⟩
    · exact ⟨fun hg ↦ h.1.not_ge hg.2, fun hg ↦ h.2.not_ge hg.1⟩
    · exact ⟨fun hg ↦ (h23.trans (h34.trans h.1)).not_ge hg.2,
        fun hg ↦ h.1.not_ge hg.2⟩
  have hCorePairs (x : ℝ) (hx : x ∈ J) :
      (x ≤ e 1 ∨ e 2 ≤ x) ∧ (x ≤ e 3 ∨ e 4 ≤ x) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    constructor
    · by_cases hi : i.val ≤ 1
      · exact Or.inl (he.monotone hi)
      · exact Or.inr (he.monotone (show (2 : Fin 6).val ≤ i.val from by omega))
    · by_cases hi : i.val ≤ 3
      · exact Or.inl (he.monotone hi)
      · exact Or.inr (he.monotone (show (4 : Fin 6).val ≤ i.val from by omega))
  have hFullPairs (x : ℝ) (hx : x ∈ S) :
      (x ≤ e 1 ∨ e 2 ≤ x) ∧ (x ≤ e 3 ∨ e 4 ≤ x) := by
    rcases Finset.mem_union.mp hx with h | h
    · exact hCorePairs x h
    rcases hExterior x h with h | h | h
    · exact ⟨Or.inl h.2.le, Or.inl ((h.2.trans (h12.trans h23)).le)⟩
    · exact ⟨Or.inr h.1.le, Or.inl h.2.le⟩
    · exact ⟨Or.inr ((h23.trans (h34.trans h.1)).le), Or.inr h.1.le⟩
  have hPairSign (p : ℝ[X]) (hp : p = Pe ∨ p = Po) :
      0 < p.eval (e 1) * p.eval (e 2) ∧ 0 < p.eval (e 3) * p.eval (e 4) := by
    obtain ⟨x, hx, y, hy, z, hz, Hpoly⟩ := hCubic p hp
    have hPos (a : ℝ) (h₁ : x < a) (h₂ : a < y) (h₃ : a < z) : 0 < p.eval a := by
      simp only [Hpoly, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂))
        (sub_neg.mpr h₃)
    have hNeg (a : ℝ) (h₁ : x < a) (h₂ : y < a) (h₃ : a < z) : p.eval a < 0 := by
      simp only [Hpoly, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (sub_neg.mpr h₃)
    exact ⟨mul_pos
      (hPos _ hx.2 (h12.trans hy.1) (h12.trans (h23.trans (h34.trans hz.1))))
      (hPos _ (hx.2.trans h12) hy.1 (h23.trans (h34.trans hz.1))),
      mul_pos_of_neg_of_neg
      (hNeg _ (hx.2.trans (h12.trans h23)) hy.2 (h34.trans hz.1))
      (hNeg _ (hx.2.trans (h12.trans (h23.trans h34))) (hy.2.trans h34) hz.1)⟩
  have hEvent (a b : Fin 6)
      (hE : 0 < Pe.eval (e a) * Pe.eval (e b)) (hO : 0 < Po.eval (e a) * Po.eval (e b)) :
      ∀ᶠ n in atTop, 0 < (P n).eval (e a) * (P n).eval (e b) := by
    obtain ⟨Nₑ, hₑ⟩ := eventually_atTop.mp
      (((hPe _ (heS a)).mul (hPe _ (heS b))).eventually_const_lt hE)
    obtain ⟨Nₒ, hₒ⟩ := eventually_atTop.mp
      (((hPo _ (heS a)).mul (hPo _ (heS b))).eventually_const_lt hO)
    refine eventually_atTop.mpr ⟨2 * max Nₑ Nₒ, fun n hn ↦ ?_⟩
    let m := n / 2
    have hm : n = 2 * m + n % 2 := (Nat.div_add_mod n 2).symm
    have hMe : Nₑ ≤ max Nₑ Nₒ := le_max_left _ _
    have hMo : Nₒ ≤ max Nₑ Nₒ := le_max_right _ _
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, add_zero] at hm
      rw [hm]
      exact hₑ m (by omega)
    · rw [h] at hm
      rw [hm]
      exact hₒ m (by omega)
  have hEven := hPairSign Pe (Or.inl rfl)
  have hOdd := hPairSign Po (Or.inr rfl)
  have hDualSign : ∀ᶠ n in atTop,
      (K n).eval (e 1) * (K n).eval (e 2) < 0 ∧ (K n).eval (e 3) * (K n).eval (e 4) < 0 := by
    filter_upwards [(hEvent 1 2 hEven.1 hOdd.1).and (hEvent 3 4 hEven.2 hOdd.2)] with n hn
    exact ⟨dualGapSignChange S _ _ (K n) (P n) (w n) (H n) (heS 1) (heS 2) h12
      (fun x hx ↦ (hFullPairs x hx).1) (hHK n).1 (hw n _ (heS 1)).1 (hw n _ (heS 2)).1
      hn.1 (hDual n),
      dualGapSignChange S _ _ (K n) (P n) (w n) (H n) (heS 3) (heS 4) h34
      (fun x hx ↦ (hFullPairs x hx).2) (hHK n).1 (hw n _ (heS 3)).1 (hw n _ (heS 4)).1
      hn.2 (hDual n)⟩
  have hJCard : J.card = 6 := by
    simp only [J, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨l, r, hlr, hother, hAway', hPairwise⟩ :=
    finiteExteriorWindows A (e 1) (e 2) (e 3) (e 4) h12 h23 h34 hAway
  have hPairLimit (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (ρ σ : ℝ),
        let Q := Lagrange.nodal A id * (X - C ρ) * (X - C σ)
        StrictMono ψ ∧ ρ ∈ Set.Icc (e 1) (e 2) ∧ σ ∈ Set.Icc (e 3) (e 4) ∧
        (∀ j, Tendsto (fun n ↦ (K (φ (ψ n))).coeff j) atTop (𝓝 (Q.coeff j))) ∧
        (∀ j, Tendsto (fun n ↦ (K (φ (ψ n) + 1)).coeff j) atTop (𝓝 (Q.coeff j))) := by
    obtain ⟨ψ, u, R, b, hψ, hb, hParity, hu, hu0, hR, hCoeff, hCoeff', hRec⟩ :=
      finiteDualPointwiseCommonSubsequenceLimits J A 2 id w P K Pe Po H h hJA
        (by omega) (fun _ _ _ _ h ↦ h) hh (fun n ↦ (hHK n).1.ne') (fun n ↦ (hHK n).2)
        (fun n x hx ↦ ⟨(hw n x hx).1.le, (hw n x hx).2⟩)
        hDual hUpd hH hPe hPo hAW hPprod φ hφ
    let p := if b = 0 then Pe else Po
    have hp : p = Pe ∨ p = Po := by
      by_cases hb₀ : b = 0
      · exact Or.inl (if_pos hb₀)
      · exact Or.inr (if_neg hb₀)
    obtain ⟨x, hx, y, hy, z, hz, hPoly⟩ := hCubic p hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      sixNodeQuadraticSigns e p R u h x y z he hx hy hz hPoly hh (fun x _ ↦ hu0 x) hRec
    obtain ⟨ρ, hρ, σ, hσ, hRFact⟩ :=
      sixNodeLimitQuadraticRoots R (e 1) (e 2) (e 3) (e 4) hR h12 h23 h34 h₁ h₂ h₃ h₄
    refine ⟨ψ, ρ, σ, hψ, hρ, hσ, ?_, ?_⟩
    · simpa only [hRFact, ← mul_assoc] using hCoeff
    · simpa only [hRFact, ← mul_assoc] using hCoeff'
  obtain ⟨N, t, hLoc, hFact, hUniq, hConv, hInc⟩ :=
    sixNodeWindowRootOrbit A K (e 1) (e 2) (e 3) (e 4) l r h12 h23 h34 (fun n ↦ (hHK n).2)
      hlr hother hAway' hPairwise hDualSign hPairLimit
  exact ⟨N, l, r, t, hLoc, hFact, hUniq, hConv, hInc⟩

end RestartedCG
