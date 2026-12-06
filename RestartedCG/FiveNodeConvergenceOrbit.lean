module

public import RestartedCG.FiveNodeConvergenceOrbitStatement
public import RestartedCG.FiveNodeFiniteClusterConvergence
public import RestartedCG.FiveNodeFullCorePhases
public import RestartedCG.FiveNodeExteriorSingleSide
public import RestartedCG.FiveNodeGoodExteriorConvergence
public import RestartedCG.FiveNodeCommonCoreGeometry
public import RestartedCG.FiveNodeActualExclusion
public import RestartedCG.FiveNodeReflectedActualExclusion
public import RestartedCG.FiveNodeTestInterval

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

set_option maxHeartbeats 4000000 in
theorem fiveNodeConvergenceOrbit : FiveNodeConvergenceOrbit := by
  classical
  intro e A w ν P K Pe Po H α h C M data
  let J := Finset.univ.image e
  let S := J ∪ A
  let D := Lagrange.nodal J id
  let d := A.card + 1
  let E := data.dual_equations
  have he := data.ordered
  have hJ : J.card = 5 := by
    simp only [J, Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  have hh := data.energy_pos
  have hmem (i : Fin 5) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hEven (x : ℝ) (_hx : x ∈ S) :
      Tendsto (fun n ↦ (P (2 * n)).eval x) atTop (𝓝 (Pe.eval x)) :=
    tendsto_eval_of_tendsto_coefficient 3 _ Pe _ x (fun n ↦ data.degree_primal _) data.degree_even.natDegree_eq.le
      data.even_primal tendsto_const_nhds
  have hOdd (x : ℝ) (_hx : x ∈ S) :
      Tendsto (fun n ↦ (P (2 * n + 1)).eval x) atTop (𝓝 (Po.eval x)) :=
    tendsto_eval_of_tendsto_coefficient 3 _ Po _ x (fun n ↦ data.degree_primal _) data.degree_odd.natDegree_eq.le
      data.odd_primal tendsto_const_nhds
  have hProd (x : ℝ) (hx : x ∈ J) : Pe.eval x * Po.eval x = h := by
    have hZero : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
    have hEq := congrArg (Polynomial.eval x) data.product_identity
    change (Pe * Po - Polynomial.C h).eval x = (D * (X - Polynomial.C α)).eval x at hEq
    simp only [eval_sub, eval_mul, eval_C, hZero, zero_mul] at hEq
    exact sub_eq_zero.mp hEq
  by_cases hFull : ∃ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ ∧
      ∀ x ∈ J, Tendsto (fun n ↦ w (φ n) x) atTop (𝓝 (v x)) ∧ 0 < v x
  · obtain ⟨φ, v, hφ, hv⟩ := hFull
    obtain ⟨ue, uo, hPos, hOrthE, hOrthO⟩ := fiveNodeFullCorePhases J A w P K Pe Po H h data.disjoint
      hJ hh (fun n ↦ (data.energy_bounds n).1) data.energy_limit data.degree_dual data.primal_weights
      data.primal_orthogonal E.primal_nodal E.primal_update hEven hOdd data.exterior_decay hProd φ v hφ hv
    obtain ⟨re, ro, j, hj, hLoc, hPeF, hPoF, _, _, hGeom⟩ :=
      fiveNodeCommonCoreGeometry e Pe Po ue uo α h he hh data.degree_even data.degree_odd
        hPos hOrthE hOrthO data.product_identity
    have hSide := fiveNodeExteriorSingleSide J A α h C Pe Po P H w data.disjoint
      hJ hh data.eval_error_const data.product_identity data.exterior_value data.energy_bounds data.energy_limit
      data.primal_weights E.primal_update data.degree_error data.eval_error data.exterior_decay φ v hφ hv
    have hGood (l r : ℝ) (right : Bool)
        (hl : l ∈ J) (hr : r ∈ J) (hlr : l < r)
        (hGap : ∀ x ∈ J, x ≤ l ∨ r ≤ x)
        (hRight : ∀ g ∈ A, if right then r < g else g < l)
        (hSign : ∀ F : ℝ[X], F = Pe ∨ F = Po →
          F.eval l * D.derivative.eval l < 0 ∧ 0 < F.eval r * D.derivative.eval r) :
        ∃ we wo : ℝ → ℝ, ∀ x ∈ S,
          Tendsto (fun n ↦ w (2 * n) x) atTop (𝓝 (we x)) ∧
            Tendsto (fun n ↦ w (2 * n + 1) x) atTop (𝓝 (wo x)) := by
      have hGap' (x : ℝ) (hx : x ∈ S) : x ≤ l ∨ r ≤ x := by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hGap x hx
        · have hs := hRight x hx
          cases right
          · exact Or.inl (show x < l from hs).le
          · exact Or.inr (show r < x from hs).le
      obtain ⟨θ, we, wo, _, _, _, _, hLimit, _, _⟩ :=
        fiveNodeGoodExteriorConvergence J A l r h right Pe Po P K w ν H data.disjoint hJ hl hr hlr hGap'
          hRight hh (fun n ↦ (data.energy_bounds n).1) data.energy_limit hProd hSign data.degree_dual
          data.primal_weights data.dual_weights E.orthogonal E.primal_nodal E.primal_update
          E.dual_update E.dual_transport hEven hOdd data.exterior_decay
      exact ⟨we, wo, hLimit⟩
    have hCoreGap (i : Fin 4) (x : ℝ) (hx : x ∈ J) :
        x ≤ e i.castSucc ∨ e i.succ ≤ x := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases h : j.val ≤ i.val
      · exact Or.inl (he.monotone h)
      · exact Or.inr (he.monotone (show i.val + 1 ≤ j.val from by omega))
    rcases hGeom with ⟨_, hα, _, _, _, _, hPeα, hPoα, _, hSigns⟩ |
        ⟨_, hα, _, _, _, _, hPeα, hPoα, _, hSigns⟩
    · have hGood' (h : ∀ g ∈ A, e 2 < g) :=
        hGood (e 1) (e 2) true (hmem 1) (hmem 2) (he (by decide))
          (hCoreGap 1) h hSigns
      rcases hSide with hL | hR
      · by_cases hA : A.Nonempty
        · obtain ⟨g, hg⟩ := hA
          let β := max (e 2) (A.max' ⟨g, hg⟩)
          have hβ : β < α :=
            max_lt hα (hL (A.max' ⟨g, hg⟩) (Finset.max'_mem A ⟨g, hg⟩))
          have hBelow (x : ℝ) (hx : x ∈ A) : x ≤ β :=
            (Finset.le_max' A x hx).trans (le_max_right _ _)
          have hSign (b : Bool) :
              let F := if b then Pe else Po
              F.eval (e 1) * D.derivative.eval (e 1) ≤ 0 ∧
                0 ≤ F.eval (e 2) * D.derivative.eval (e 2) := by
            cases b
            · exact ⟨(hSigns Po (Or.inr rfl)).1.le, (hSigns Po (Or.inr rfl)).2.le⟩
            · exact ⟨(hSigns Pe (Or.inl rfl)).1.le, (hSigns Pe (Or.inl rfl)).2.le⟩
          exact (fiveNodeActualExclusion J A α (e 1) (e 2) g h M β Pe Po P K w ν H
            data.disjoint hJ (hmem 1) (hmem 2) hg hh data.coeff_error_const (le_max_left _ _) hβ hBelow
            data.product_identity data.exterior_value hPeα hPoα hSign data.degree_primal
            data.degree_even.natDegree_eq.le data.degree_odd.natDegree_eq.le data.even_primal data.odd_primal
            data.product_limit data.energy_limit data.energy_bounds data.coeff_error data.degree_dual
            data.primal_weights data.dual_weights
            (by simpa only [ForsytheCG.finiteMoment] using E.orthogonal) E.primal_nodal E.dual_nodal E.primal_update
            E.dual_update E.dual_transport data.exterior_decay φ v hφ hv).elim
        · exact hGood' (fun g hg ↦ (hA ⟨g, hg⟩).elim)
      · exact hGood' (fun g hg ↦ hα.trans (hR g hg))
    · have hGood' (h : ∀ g ∈ A, g < e 2) :=
        hGood (e 2) (e 3) false (hmem 2) (hmem 3) (he (by decide))
          (hCoreGap 2) h hSigns
      rcases hSide with hL | hR
      · exact hGood' (fun g hg ↦ (hL g hg).trans hα)
      · by_cases hA : A.Nonempty
        · obtain ⟨g, hg⟩ := hA
          let β := min (e 2) (A.min' ⟨g, hg⟩)
          have hβ : α < β :=
            lt_min hα (hR (A.min' ⟨g, hg⟩) (Finset.min'_mem A ⟨g, hg⟩))
          have hAbove (x : ℝ) (hx : x ∈ A) : β ≤ x :=
            (min_le_right _ _).trans (Finset.min'_le A x hx)
          have hSign (b : Bool) :
              let F := if b then Pe else Po
              F.eval (e 2) * D.derivative.eval (e 2) ≤ 0 ∧
                0 ≤ F.eval (e 3) * D.derivative.eval (e 3) := by
            cases b
            · exact ⟨(hSigns Po (Or.inr rfl)).1.le, (hSigns Po (Or.inr rfl)).2.le⟩
            · exact ⟨(hSigns Pe (Or.inl rfl)).1.le, (hSigns Pe (Or.inl rfl)).2.le⟩
          exact (fiveNodeReflectedActualExclusion J A ((∑ x ∈ S, |x|) + 1) α (e 2) (e 3) g h M β Pe Po P K w ν H
            data.disjoint hJ (hmem 2) (hmem 3) hg hh data.coeff_error_const hβ (min_le_left _ _) hAbove
            data.product_identity data.exterior_value hPeα hPoα hSign data.degree_primal
            data.degree_even.natDegree_eq.le data.degree_odd.natDegree_eq.le data.even_primal data.odd_primal
            data.product_limit data.energy_limit data.energy_bounds data.coeff_error data.degree_dual
            data.primal_weights data.dual_weights
            (by simpa only [ForsytheCG.finiteMoment] using E.orthogonal) E.primal_nodal E.dual_nodal E.primal_update
            E.dual_update E.dual_transport data.exterior_decay φ v hφ hv).elim
        · exact hGood' (fun g hg ↦ (hA ⟨g, hg⟩).elim)
  · have hNo (φ : ℕ → ℕ) (v : ℝ → ℝ) (hφ : StrictMono φ)
      (hv : ∀ x ∈ J, Tendsto (fun n ↦ w (φ n) x) atTop (𝓝 (v x)) ∧ 0 < v x) : False :=
      hFull ⟨φ, v, hφ, hv⟩
    have hFin := fiveNodeFiniteClusterConvergence J A w P K Pe Po H h data.disjoint hJ hh
      (fun n ↦ (data.energy_bounds n).1) data.degree_dual data.primal_weights E.primal_nodal E.primal_update
      data.energy_limit hEven hOdd data.exterior_decay hProd hNo
    obtain ⟨_, we, _, _, he, _, _⟩ := hFin 0 (by decide)
    obtain ⟨_, wo, _, _, ho, _, _⟩ := hFin 1 le_rfl
    exact ⟨we, wo, fun x hx ↦ ⟨by simpa only [add_zero] using he x hx, ho x hx⟩⟩

end RestartedCG
