module

public import ProofProject.FourNodeLagrange

@[expose] public section


/-!
# The scalar coordinate on a four-node face
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finite_point_moments_zero
    {n : ℕ} {lam x : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = n)
    (hxout : ∀ i ∉ S, x i = 0)
    (hmom : ∀ j : Fin n, ∑ i, x i * lam i ^ (j : ℕ) = 0) :
    x = 0 := by
  let e : Fin n ≃ S := Fintype.equivOfCardEq (by simpa [hS])
  let nodes : Fin n → ℝ := fun j ↦ lam (e j)
  let coeff : Fin n → ℝ := fun j ↦ x (e j)
  have hnodes : Function.Injective nodes := by
    intro p q hpq
    exact e.injective (Subtype.ext (hlam hpq))
  have hcoeff : coeff = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hnodes
    intro j
    calc
      ∑ k : Fin n, coeff k * nodes k ^ (j : ℕ) =
          ∑ u : S, x u * lam u ^ (j : ℕ) := by
        simpa [coeff, nodes] using
          e.sum_comp (fun u : S ↦ x u * lam u ^ (j : ℕ))
      _ = ∑ i ∈ S, x i * lam i ^ (j : ℕ) := by
        symm
        exact Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
      _ = ∑ i, x i * lam i ^ (j : ℕ) := by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        rw [hxout i hi, zero_mul]
      _ = 0 := hmom j
  funext i
  by_cases hi : i ∈ S
  · let u : S := ⟨i, hi⟩
    let j : Fin n := e.symm u
    have hj := congrFun hcoeff j
    change x (e j) = 0 at hj
    simpa [j, u] using hj
  · exact hxout i hi

/-- The smooth extension of the four-node family parameter. -/
def fourNodeAlpha (lam : ι → ℝ) (S : Finset ι) (w : ι → ℝ) : ℝ :=
  (∑ i ∈ S, lam i) -
    (∑ i, w i * twoMonicEval lam w (lam i) * lam i ^ 3) /
      twoMonicEnergy lam w

/-- The four-node identities, expressed with Mathlib's Lagrange nodal weights. -/
theorem fourNode_weight_times_orthogonal_eval
    {lam w : ι → ℝ} (hlam : Function.Injective lam)
    {S : Finset ι} (hS : S.card = 4)
    (hwout : ∀ i ∉ S, w i = 0)
    (hdet : twoMomentDet lam w ≠ 0)
    (hH : twoMonicEnergy lam w ≠ 0) (i : ι) (hi : i ∈ S) :
    w i * twoMonicEval lam w (lam i) =
      twoMonicEnergy lam w * (lam i - fourNodeAlpha lam S w) *
        Lagrange.nodalWeight S lam i := by
  let P : ℝ → ℝ := fun t ↦ twoMonicEval lam w t
  let H := twoMonicEnergy lam w
  let x : ι → ℝ := fun i ↦ w i * P (lam i)
  let a := fourNodeAlpha lam S w
  let c : ι → ℝ := fun i ↦
    if i ∈ S then H * (lam i - a) * Lagrange.nodalWeight S lam i else 0
  let d : ι → ℝ := fun i ↦ x i - c i
  have hxout : ∀ j ∉ S, x j = 0 := by
    intro j hj
    simp [x, hwout j hj]
  have hcout : ∀ j ∉ S, c j = 0 := by
    intro j hj
    simp [c, hj]
  have hdout : ∀ j ∉ S, d j = 0 := by
    intro j hj
    simp [d, hxout j hj, hcout j hj]
  have hx0 : ∑ j, x j = 0 := by
    simpa [x, P] using twoMonic_orthogonal_zero (lam := lam) (w := w) hdet
  have hx1 : ∑ j, x j * lam j = 0 := by
    simpa [x, P] using twoMonic_orthogonal_one (lam := lam) (w := w) hdet
  have hx2 : ∑ j, x j * lam j ^ 2 = H := by
    have he : H =
        (∑ j, x j * lam j ^ 2) +
          twoMonicLinearCoeff lam w * (∑ j, x j * lam j) +
          twoMonicConstantCoeff lam w * (∑ j, x j) := by
      dsimp [H]
      unfold twoMonicEnergy
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [x, P]
      unfold twoMonicEval
      ring
    rw [hx0, hx1] at he
    simpa using he.symm
  have hx3 : ∑ j, x j * lam j ^ 3 = H *
      ((∑ j ∈ S, lam j) - a) := by
    have ha : a = (∑ j ∈ S, lam j) -
        (∑ j, x j * lam j ^ 3) / H := by
      rfl
    rw [ha]
    rw [sub_sub_cancel, mul_div_cancel₀ _ hH]
  have hlamS : Set.InjOn lam S := hlam.injOn
  have hrestrict (g : ι → ℝ) :
      (∑ j, if j ∈ S then g j else 0) = ∑ j ∈ S, g j := by
    calc
      (∑ j, if j ∈ S then g j else 0) =
          ∑ j ∈ S, (if j ∈ S then g j else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _ hj
        simp [hj]
      _ = ∑ j ∈ S, g j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [hj]
  have hc_restrict (q : ℕ) :
      (∑ j, c j * lam j ^ q) =
        ∑ j ∈ S,
          (H * (lam j - a) * Lagrange.nodalWeight S lam j) * lam j ^ q := by
    calc
      (∑ j, c j * lam j ^ q) =
          ∑ j, if j ∈ S then
            (H * (lam j - a) * Lagrange.nodalWeight S lam j) * lam j ^ q
          else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [c]
        split <;> simp_all
      _ = ∑ j ∈ S,
          (H * (lam j - a) * Lagrange.nodalWeight S lam j) * lam j ^ q :=
        hrestrict _
  have hc_formula (q : ℕ) :
      (∑ j, c j * lam j ^ q) =
        H * ((∑ j ∈ S, lam j ^ (q + 1) * Lagrange.nodalWeight S lam j) -
          a * (∑ j ∈ S, lam j ^ q * Lagrange.nodalWeight S lam j)) := by
    rw [hc_restrict]
    calc
      (∑ j ∈ S,
          (H * (lam j - a) * Lagrange.nodalWeight S lam j) * lam j ^ q) =
          ∑ j ∈ S,
            (H * (lam j ^ (q + 1) * Lagrange.nodalWeight S lam j) -
              H * a * (lam j ^ q * Lagrange.nodalWeight S lam j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = H * (∑ j ∈ S, lam j ^ (q + 1) * Lagrange.nodalWeight S lam j) -
          H * a * (∑ j ∈ S, lam j ^ q * Lagrange.nodalWeight S lam j) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = H * ((∑ j ∈ S, lam j ^ (q + 1) * Lagrange.nodalWeight S lam j) -
          a * (∑ j ∈ S, lam j ^ q * Lagrange.nodalWeight S lam j)) := by
        ring
  have hc0 : ∑ j, c j = 0 := by
    have hlag0 : (∑ j ∈ S, Lagrange.nodalWeight S lam j) = 0 := by
      simpa only [pow_zero, one_mul] using
        lagrange_four_moment_zero hlamS hS (j := 0) (by omega)
    have hlag1 : (∑ j ∈ S,
        lam j * Lagrange.nodalWeight S lam j) = 0 := by
      simpa only [pow_one] using
        lagrange_four_moment_zero hlamS hS (j := 1) (by omega)
    have h := hc_formula 0
    simp only [pow_zero, mul_one, zero_add, one_mul] at h
    rw [h]
    simp only [pow_one]
    rw [hlag0, hlag1]
    norm_num
  have hc1 : ∑ j, c j * lam j = 0 := by
    have hlag1 : (∑ j ∈ S,
        lam j * Lagrange.nodalWeight S lam j) = 0 := by
      simpa only [pow_one] using
        lagrange_four_moment_zero hlamS hS (j := 1) (by omega)
    have hlag2 : (∑ j ∈ S,
        lam j ^ 2 * Lagrange.nodalWeight S lam j) = 0 :=
      lagrange_four_moment_zero hlamS hS (j := 2) (by omega)
    have h := hc_formula 1
    norm_num at h
    rw [h]
    rw [hlag1, hlag2]
    norm_num
  have hc2 : ∑ j, c j * lam j ^ 2 = H := by
    rw [hc_formula 2]
    norm_num
    rw [lagrange_four_moment_three hlamS hS,
      lagrange_four_moment_zero hlamS hS (j := 2) (by omega)]
    ring
  have hc3 : ∑ j, c j * lam j ^ 3 = H *
      ((∑ j ∈ S, lam j) - a) := by
    rw [hc_formula 3]
    norm_num
    rw [lagrange_four_moment_four hlamS hS,
      lagrange_four_moment_three hlamS hS]
    simp
  have hdmom : ∀ q : Fin 4, ∑ j, d j * lam j ^ (q : ℕ) = 0 := by
    intro q
    fin_cases q
    · simpa [d] using sub_eq_zero.mpr (hx0.trans hc0.symm)
    · have : (∑ j, d j * lam j) = (∑ j, x j * lam j) - ∑ j, c j * lam j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp [d]
        ring
      simpa using this.trans (by rw [hx1, hc1]; ring)
    · have : (∑ j, d j * lam j ^ 2) =
          (∑ j, x j * lam j ^ 2) - ∑ j, c j * lam j ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp [d]
        ring
      simpa using this.trans (by rw [hx2, hc2]; ring)
    · have : (∑ j, d j * lam j ^ 3) =
          (∑ j, x j * lam j ^ 3) - ∑ j, c j * lam j ^ 3 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp [d]
        ring
      simpa using this.trans (by rw [hx3, hc3]; ring)
  have hd : d = 0 := finite_point_moments_zero hlam hS hdout hdmom
  have hdi := congrFun hd i
  change x i - c i = 0 at hdi
  have hci : c i = H * (lam i - a) * Lagrange.nodalWeight S lam i := by
    simp [c, hi]
  change w i * twoMonicEval lam w (lam i) =
    twoMonicEnergy lam w * (lam i - fourNodeAlpha lam S w) *
      Lagrange.nodalWeight S lam i
  dsimp [x, P, H, a] at hdi hci ⊢
  rw [hci] at hdi
  linarith

end

end ProofProject
