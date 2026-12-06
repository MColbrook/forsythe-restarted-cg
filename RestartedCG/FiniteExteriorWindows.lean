module

public import RestartedCG.FiniteExteriorWindowsStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

theorem finiteExteriorWindows : FiniteExteriorWindows := by
  classical
  intro A a b c d hab hbc hcd hA
  let ds (g l r : ℝ) := max (l - g) (g - r)
  let C (g : ℝ) := insert (ds g a b) (insert (ds g c d) ((A.erase g).image fun x ↦ |g - x|))
  have hCN (g : ℝ) : (C g).Nonempty := ⟨ds g a b, Finset.mem_insert_self _ _⟩
  let δ (g : ℝ) := (C g).min' (hCN g) / 3
  let l g := g - δ g
  let r g := g + δ g
  have hSide (g l r : ℝ) (h : g ∉ Set.Icc l r) : g < l ∨ r < g := by
    by_cases hg : g < l
    · exact Or.inl hg
    · exact Or.inr (lt_of_not_ge (fun h' ↦ h ⟨le_of_not_gt hg, h'⟩))
  have hDs (g l r : ℝ) (hlr : l < r) (h : g ∉ Set.Icc l r) :
      0 < ds g l r := by
    rcases hSide g l r h with hx | hy
    · exact (sub_pos.mpr hx).trans_le (le_max_left _ _)
    · exact (sub_pos.mpr hy).trans_le (le_max_right _ _)
  have hδ (g : ℝ) (hg : g ∈ A) : 0 < δ g := by
    dsimp only [δ]
    apply div_pos _ (by norm_num)
    have hm := Finset.min'_mem (C g) (hCN g)
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact hDs g a b hab (hA g hg).1
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
      exact hDs g c d hcd (hA g hg).2
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hx).1.symm)
  have hδLe (g v : ℝ) (hv : v ∈ C g) : δ g ≤ v / 3 := by
    dsimp only [δ]
    exact div_le_div_of_nonneg_right (Finset.min'_le _ _ hv) (by norm_num)
  have hGL (g z : ℝ) (hz : z ∈ A) (hne : z ≠ g) : δ g ≤ |g - z| / 3 :=
    hδLe g _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩, rfl⟩)))
  have hW (g : ℝ) (hg : g ∈ A) : l g < g ∧ g < r g := by
    dsimp only [l, r]
    constructor <;> linarith [hδ g hg]
  have hAvoid (g l' r' : ℝ) (hlr : l' < r') (hg : g ∉ Set.Icc l' r')
      (hbd : δ g ≤ ds g l' r' / 3) : r g < l' ∨ r' < l g := by
    rcases hSide g l' r' hg with hx | hy
    · have hEq : ds g l' r' = l' - g :=
        max_eq_left (by linarith)
      rw [hEq] at hbd
      exact Or.inl (by dsimp only [r]; linarith)
    · have hEq : ds g l' r' = g - r' :=
        max_eq_right (by linarith)
      rw [hEq] at hbd
      exact Or.inr (by dsimp only [l]; linarith)
  have hOutside (g : ℝ) (hg : g ∈ A) : (r g < a ∨ b < l g) ∧ (r g < c ∨ d < l g) :=
    ⟨hAvoid g a b hab (hA g hg).1 (hδLe g _ (Finset.mem_insert_self _ _)),
      hAvoid g c d hcd (hA g hg).2 (hδLe g _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩
  have hNear (g q : ℝ) (hq : q ∈ A) (hne : q ≠ g) : q < l g ∨ r g < q := by
    have h := hGL g q hq hne
    rcases lt_or_gt_of_ne hne with hg | hg
    · rw [abs_of_pos (sub_pos.mpr hg)] at h
      exact Or.inl (by dsimp only [l]; linarith)
    · rw [abs_of_neg (sub_neg.mpr hg)] at h
      exact Or.inr (by dsimp only [r]; linarith)
  refine ⟨l, r, hW, fun g _ q hq hne ↦ hNear g q hq hne, hOutside, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases i with i | i
  · rcases j with j | j
    · fin_cases i <;> fin_cases j
      · exact hij rfl
      · change x ∈ Set.Ioo a b at hxi
        change x ∈ Set.Ioo c d at hxj
        exact lt_irrefl _ (hxi.2.trans (hbc.trans hxj.1))
      · change x ∈ Set.Ioo c d at hxi
        change x ∈ Set.Ioo a b at hxj
        exact lt_irrefl _ (hxj.2.trans (hbc.trans hxi.1))
      · exact hij rfl
    · change x ∈ Set.Ioo (l j) (r j) at hxj
      fin_cases i
      · change x ∈ Set.Ioo a b at hxi
        rcases (hOutside j j.property).1 with h | h
        · exact lt_irrefl _ (hxi.1.trans (hxj.2.trans h))
        · exact lt_irrefl _ (hxi.2.trans (h.trans hxj.1))
      · change x ∈ Set.Ioo c d at hxi
        rcases (hOutside j j.property).2 with h | h
        · exact lt_irrefl _ (hxi.1.trans (hxj.2.trans h))
        · exact lt_irrefl _ (hxi.2.trans (h.trans hxj.1))
  · change x ∈ Set.Ioo (l i) (r i) at hxi
    rcases j with j | j
    · fin_cases j
      · change x ∈ Set.Ioo a b at hxj
        rcases (hOutside i i.property).1 with h | h
        · exact lt_irrefl _ (hxj.1.trans (hxi.2.trans h))
        · exact lt_irrefl _ (hxj.2.trans (h.trans hxi.1))
      · change x ∈ Set.Ioo c d at hxj
        rcases (hOutside i i.property).2 with h | h
        · exact lt_irrefl _ (hxj.1.trans (hxi.2.trans h))
        · exact lt_irrefl _ (hxj.2.trans (h.trans hxi.1))
    · change x ∈ Set.Ioo (l j) (r j) at hxj
      have hne : (i : ℝ) ≠ j := fun h ↦ hij (congrArg Sum.inr (Subtype.ext h))
      have hI := hGL i j j.property hne.symm
      have hJ := hGL j i i.property hne
      rcases lt_or_gt_of_ne hne with h | h
      · have he : r i < l j := by
          dsimp only [r, l]
          rw [abs_of_neg (sub_neg.mpr h)] at hI
          rw [abs_of_pos (sub_pos.mpr h)] at hJ
          linarith
        exact lt_irrefl _ (hxj.1.trans (hxi.2.trans he))
      · have he : r j < l i := by
          dsimp only [r, l]
          rw [abs_of_pos (sub_pos.mpr h)] at hI
          rw [abs_of_neg (sub_neg.mpr h)] at hJ
          linarith
        exact lt_irrefl _ (hxi.1.trans (hxj.2.trans he))

end RestartedCG
