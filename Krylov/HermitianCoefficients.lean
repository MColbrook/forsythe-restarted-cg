module
public import Krylov.HermitianResidual
public import ProofProject.GeneralMomentGramInverse
import ProofProject.PolynomialOrbitRealization

/-! # Uniform coercivity and cancellation for Hermitian minimum residual iteration

The Gram inverse estimate uses the compact regular-family theorem from
`ProofProject.GeneralMomentGramInverse`. The Gram matrix here is for
the variations t, ..., t^s, as required by residual normalisation at zero.
-/
@[expose] public section
noncomputable section
open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι]

theorem uniform_gram {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hmin : ∀ k, minimizes s x (w k) (p k))
    {c : ℝ} (hc : 0 < c) (hlow : ∀ k, c ≤ energy x (w k) (p k)) :
    ∃ G : ℝ, 0 < G ∧ ∀ W ∈ closure (Set.range w),
      let M := finiteMomentGram s x (fun i ↦ W i * x i ^ 2)
      M⁻¹*M = 1 ∧ matrixAbsSum M⁻¹ ≤ G := by
  classical
  let K := closure (Set.range w)
  have hcube : K ⊆ Set.Icc (0 : ι → ℝ) 1 := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨k, rfl⟩
    refine ⟨hw k, fun i ↦ ?_⟩
    change w k i ≤ 1
    rw [← hw1 k]
    exact Finset.single_le_sum (fun j _ ↦ hw k j) (Finset.mem_univ i)
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure hcube
  let φ := fun W : ι → ℝ ↦ fun i ↦ W i * x i^2
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have hsub (W) (hW : W ∈ K) : ∃ f : Fin s ↪ ι, ∀ j, 0 < W (f j) := by
    obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hW
    choose seq hseq using hv
    let J := Finset.univ.filter (fun i ↦ W i ≠ 0)
    have hgrade := limiting_grade hc hlow hmin
      (seq := seq) (w' := W) (fun i ↦ by
        simpa only [hseq] using tendsto_pi_nhds.mp hvlim i)
      (J.image x) (by rintro _ hx'; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx'; exact hx0 j)
      (fun i hi ↦ Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have hcard : Fintype.card (Fin s) ≤ Fintype.card J := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        (Nat.le_succ s).trans (hgrade.trans Finset.card_image_le)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨f.trans (Function.Embedding.subtype (fun i ↦ i ∈ J)), fun j ↦ ?_⟩
    exact lt_of_le_of_ne ((hcube hW).1 (f j)) (Ne.symm (Finset.mem_filter.mp (f j).2).2)
  obtain ⟨G, hG, hbound⟩ :=
    exists_uniform_finiteMomentGram_inverse_bound_of_pointwise_positive_subsystem
      (r := s) x (hK.image hφ)
      (by rintro _ ⟨W,hW,rfl⟩ i; exact mul_nonneg ((hcube hW).1 i) (sq_nonneg _))
      (by rintro _ ⟨W,hW,rfl⟩; obtain ⟨f,hf⟩ := hsub W hW
          exact ⟨f, hx.comp f.injective, fun j ↦ mul_pos (hf j) (sq_pos_of_ne_zero (hx0 _))⟩)
  exact ⟨G, hG, fun W hW ↦ hbound (φ W) ⟨W,hW,rfl⟩⟩

/-- The exact first-variation identity with a squared two-step defect. -/
theorem second_order_identity {s : ℕ} {x w : ι → ℝ} {p q r v : ℝ[X]}
    (hp : minimizes s x w p) (hP : energy x w p ≠ 0)
    (hv : v.eval 0 = 0) (hd : v.natDegree ≤ s) :
    let H := energy x w p
    let w' := fun i ↦ w i * p.eval (x i)^2/H
    let H' := energy x w' q
    let w'' := fun i ↦ w' i * q.eval (x i)^2/H'
    let Q := fun i ↦ p.eval (x i)*q.eval (x i)
    minimizes s x w' q → H' ≠ 0 → minimizes s x w'' r →
    (∑ i, w'' i * (r-p).eval (x i) * v.eval (x i)) =
      -(∑ i, w i * p.eval (x i) * v.eval (x i) * (Q i-H')^2) / (H*H') := by
  intro H w' H' w'' Q hq hQ hr
  have h := general_double_orthogonality
    (w₀ := w) (w₁ := w') (w₂ := w'')
    (p₀ := fun i ↦ p.eval (x i)) (p₁ := fun i ↦ q.eval (x i))
    (p₂ := fun i ↦ r.eval (x i)) (phi := fun i ↦ v.eval (x i))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hP hQ
    (orthogonality hp hv hd) (orthogonality hq hv hd) (orthogonality hr hv hd)
  simpa only [Q,eval_sub, div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using h

private def coeffs (s : ℕ) (p : ℝ[X]) (j : Fin s) := p.coeff (j.val+1)

private theorem expansion {s : ℕ} {p : ℝ[X]} (hp : admissible s p) (t : ℝ) :
    p.eval t = 1 + ∑ j : Fin s, coeffs s p j * t^(j.val+1) := by
  dsimp only [coeffs]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff (j+1)*t^(j+1)) s]
  rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp.2), Finset.sum_range_succ']
  simp [coeff_zero_eq_eval_zero, hp.1, add_comm]

private theorem gram_eval {s : ℕ} {p : ℝ[X]} (hp : admissible s p)
    (x w : ι → ℝ) (j : Fin s) :
    (finiteMomentGram s x (fun i ↦ w i*x i^2)).mulVec (coeffs s p) j =
      ∑ i, w i * (p.eval (x i)-1) * x i^(j.val+1) := by
  rw [finiteMomentGram_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [expansion hp, add_sub_cancel_left]
  simp only [lowerPolynomialEval, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_succ, pow_succ]
  ring

private theorem moment_power {s : ℕ} {p : ℝ[X]} {x w : ι → ℝ}
    (hp : minimizes s x w p) (j : Fin s) :
    ∑ i, w i*p.eval (x i)*x i^(j.val+1) = 0 := by
  simpa using orthogonality (v := X^(j.val+1)) hp (by simp)
    (by simp : (X^(j.val+1) : ℝ[X]).natDegree ≤ s)

/-- An explicit finite constant bounds the coefficients and the nodal
quantities entering the squared-defect estimate, uniformly in time. -/
theorem coefficient_bounds {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hmin : ∀ k, minimizes s x (w k) (p k))
    {c : ℝ} (hc : 0 < c) (hlow : ∀ k, c ≤ energy x (w k) (p k)) :
    ∃ B : ℝ, 0 < B ∧ (∀ k j : ℕ, |(p k).coeff j| ≤ B) ∧
      ∀ k i (j : Fin s), |(p k).eval (x i) * x i^(j.val+1)| ≤ B := by
  obtain ⟨G,hG,hgram⟩ := uniform_gram hx hx0 hw hw1 hmin hc hlow
  let M := 1 + ∑ i : ι, ∑ j : Fin s, |x i^(j.val+1)|
  have hM : 0 < M := by dsimp [M]; positivity
  have hpow (i) (j : Fin s) : |x i^(j.val+1)| ≤ M := by
    refine le_trans (Finset.single_le_sum (f := fun l : Fin s ↦ |x i^(l.val+1)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) ?_
    have hh := Finset.single_le_sum (f := fun i : ι ↦ ∑ j : Fin s, |x i^(j.val+1)|)
      (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ i)
    dsimp [M]; linarith
  have hcoeff (k) (j : Fin s) : |coeffs s (p k) j| ≤ G*M := by
    let A := finiteMomentGram s x (fun i ↦ w k i*x i^2)
    let d := fun j : Fin s ↦ -∑ i, w k i*x i^(j.val+1)
    have heq : A.mulVec (coeffs s (p k)) = d := by
      funext l
      rw [show A = _ from rfl, gram_eval (hmin k).1]
      dsimp [d]
      have hsum := moment_power (hmin k) l
      calc
        _ = (∑ i, w k i*(p k).eval (x i)*x i^(l.val+1)) - ∑ i, w k i*x i^(l.val+1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _; ring
        _ = _ := by rw [hsum,zero_sub]
    have hg := hgram (w k) (subset_closure (Set.mem_range_self k))
    have hd (l : Fin s) : |d l| ≤ M := by
      dsimp [d]
      rw [abs_neg]
      calc
        _ ≤ ∑ i, |w k i*x i^(l.val+1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, w k i*M := Finset.sum_le_sum (fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hw k i)]
          exact mul_le_mul_of_nonneg_left (hpow i l) (hw k i))
        _ = M := by rw [← Finset.sum_mul,hw1,one_mul]
    exact (coefficient_abs_le_of_leftInverse hg.1 heq hM.le hd j).trans
      (mul_le_mul_of_nonneg_right hg.2 hM.le)
  let E := 1 + s*(G*M*M)
  have hE : 0 < E := by dsimp [E]; positivity
  let B := max 1 (max (G*M) (E*M))
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro k j
    cases j with
    | zero =>
      rw [coeff_zero_eq_eval_zero, (hmin k).1.1, abs_one]
      exact le_max_left _ _
    | succ j =>
      by_cases hj : j < s
      · exact (hcoeff k ⟨j,hj⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hmin k).1.2 (by omega)),abs_zero]
        exact (zero_le_one.trans (le_max_left _ _))
  · intro k i j
    have hp : |(p k).eval (x i)| ≤ E := by
      rw [expansion (hmin k).1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]
      dsimp only [E]
      apply add_le_add (le_refl 1)
      calc
        _ ≤ ∑ l : Fin s, |coeffs s (p k) l * x i^(l.val+1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin s, G*M*M := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hcoeff k l) (hpow i l) (abs_nonneg _) (mul_nonneg hG.le hM.le)
        _ = _ := by simp
    rw [abs_mul]
    exact (mul_le_mul hp (hpow i j) (abs_nonneg _) hE.le).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The change of the coefficients over two restarts is bounded by a
constant times the increase of the squared one-cycle residual ratio. -/
theorem coefficient_increment {s : ℕ} {x : ι → ℝ} {w : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hm : ∀ k, minimizes s x (w k) (p k)) (hpos : ∀ k, 0 < energy x (w k) (p k))
    (hstep : ∀ k i, w (k+1) i = w k i*(p k).eval (x i)^2 / energy x (w k) (p k)) :
    let H := fun k ↦ energy x (w k) (p k)
    ∃ C : ℝ, 0 < C ∧ ∀ k j, |(p (k+2) - p k).coeff j| ≤ C*(H (k+1)-H k) := by
  intro H
  have hmono := (energy_limit hw hw1 hm hpos hstep).1
  have hlow (k) : H 0 ≤ H k := hmono (Nat.zero_le k)
  obtain ⟨B,hB,_,hb⟩ := coefficient_bounds hx hx0 hw hw1 hm (hpos 0) hlow
  obtain ⟨G,hG,hg⟩ := uniform_gram hx hx0 hw hw1 hm (hpos 0) hlow
  let C := G*(B/H 0)
  refine ⟨C, mul_pos hG (div_pos hB (hpos 0)), ?_⟩
  intro k j
  have hδ : 0 ≤ H (k+1)-H k := sub_nonneg.mpr (hmono (Nat.le_succ _))
  have hC : 0 ≤ C := (mul_pos hG (div_pos hB (hpos 0))).le
  rw [coeff_sub]
  cases j with
  | zero => simpa only [coeff_zero_eq_eval_zero, (hm _).1.1, sub_self, abs_zero]
      using mul_nonneg hC hδ
  | succ j =>
    by_cases hj : j < s
    · let A := finiteMomentGram s x (fun i ↦ w (k+2) i*x i^2)
      let d : Fin s → ℝ := fun l ↦
        ∑ i, w (k+2) i * ((p (k+2)).eval (x i)-(p k).eval (x i)) * x i^(l.val+1)
      have hmat : A.mulVec (coeffs s (p (k+2)) - coeffs s (p k)) = d := by
        funext l
        simp only [A, Matrix.mulVec_sub, Pi.sub_apply, gram_eval (hm _).1, d,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      have hvar := (variance_identity (hw1 k) (hm k) (hm (k+1)).1 (hpos k).ne').2.2
      rw [show (fun i ↦ w k i*(p k).eval (x i)^2 / energy x (w k) (p k)) =
        w (k+1) from funext fun i ↦ (hstep k i).symm] at hvar
      have hd (l : Fin s) : |d l| ≤ (B/H 0)*(H (k+1)-H k) := by
        have hmoment (t) := moment_power (hm t) l
        have est := general_double_orthogonality_abs_le (hstep k) (hstep (k+1))
          (hpos k) (hpos (k+1)) (hmoment k) (hmoment (k+1)) (hmoment (k+2))
          (hw k) hB.le (fun i ↦ hb k i l) (mul_nonneg (hpos (k+1)).le hδ) hvar.le
        have hdv : B / H k ≤ B / H 0 := div_le_div_of_nonneg_left hB.le (hpos 0) (hlow k)
        apply est.trans
        calc
          B * (H (k+1)*(H (k+1)-H k))/(H k*H (k+1)) = (B/H k)*(H (k+1)-H k) := by
            field_simp [show H k ≠ 0 from (hpos k).ne', show H (k+1) ≠ 0 from (hpos (k+1)).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hdv hδ
      have hnorm := hg (w (k+2)) (subset_closure (Set.mem_range_self _))
      have hE := mul_nonneg (div_nonneg hB.le (hpos 0).le) hδ
      have hdiff := coefficient_abs_le_of_leftInverse hnorm.1 hmat hE hd ⟨j,hj⟩
      exact hdiff.trans ((mul_le_mul_of_nonneg_right hnorm.2 hE).trans_eq (by dsimp [C]; ring))
    · have hd (n) : (p n).coeff (j+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hm n).1.2 (by omega))
      simp only [hd, sub_self, abs_zero]; exact mul_nonneg hC hδ

end ForsytheKrylov.Hermitian
