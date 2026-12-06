module
public import Krylov.HermitianMinimal

/-! # Minimum-residual steps on a spectrum invariant under negation -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.Opposite
open Hermitian

theorem contract_monomial_two (j : ℕ) (v : ℝ) :
    contract 2 (monomial j v) = if Even j then monomial (j/2) v else 0 := by
  classical
  ext i
  rw [coeff_contract (by decide : 2 ≠ 0)]
  by_cases he : Even j
  · simp only [he,ite_true,coeff_monomial]
    have hs : j=i*2 ↔ j/2=i := by obtain ⟨k,rfl⟩ := he; omega
    simp [hs]
  · have hn : j ≠ i*2 := fun h ↦ he ⟨i,by omega⟩
    simp [he,coeff_monomial,hn]

theorem contract_eval (p : ℝ[X]) (a : ℝ) :
    2*(contract 2 p).eval (a^2) = p.eval a+p.eval (-a) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [contract_add (by decide : 2 ≠ 0)]
    simp only [eval_add]; linarith
  | monomial j v =>
    rw [contract_monomial_two]
    rcases Nat.even_or_odd j with ⟨m,hm⟩ | ⟨m,hm⟩
    · have hmul : j=2*m := by omega
      simp [hmul,eval_monomial,pow_mul]; ring
    · have hh : Odd j := ⟨m,hm⟩
      have hn : ¬ Even j := fun ⟨k,hk⟩ ↦ by omega
      simp only [hn,ite_false,eval_zero,eval_monomial,hh.neg_pow]; ring

theorem contract_admissible {s : ℕ} {p : ℝ[X]} (hp : admissible s p) :
    admissible (s/2) (contract 2 p) := by
  refine ⟨?_,?_⟩
  · simpa [←coeff_zero_eq_eval_zero,coeff_contract (by decide : 2 ≠ 0)] using hp.1
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; rw [coeff_contract (by decide : 2 ≠ 0)]
    apply coeff_eq_zero_of_natDegree_lt; have := hp.2; omega

theorem expand_admissible {s : ℕ} {p : ℝ[X]} (hp : admissible (s/2) p) :
    admissible s (expand ℝ 2 p) := by
  refine ⟨?_,?_⟩
  · simpa [expand_eq_comp_X_pow,eval_comp] using hp.1
  · rw [natDegree_expand]; have := hp.2; omega

variable {ι : Type*} [Fintype ι]
def nodes (a : ι → ℝ) (i : Bool × ι) := if i.1 then -a i.2 else a i.2
def pairWeight (w : ι → ℝ) (i : Bool × ι) := w i.2 / 2

theorem mass_eq (a w : ι → ℝ) (p : ℝ[X]) :
    energy (nodes a) (pairWeight w) p =
      energy (fun i ↦ (a i)^2) w (contract 2 p) +
        ∑ i, w i*((p.eval (a i)-p.eval (-a i))/2)^2 := by
  unfold energy
  rw [Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [nodes,pairWeight,ite_true,ite_false,Bool.false_eq_true]
  have he := contract_eval p (a i)
  linear_combination -w i/4*(2*(contract 2 p).eval ((a i)^2)+p.eval (a i)+p.eval (-a i))*he

theorem expand_mass (a w : ι → ℝ) (q : ℝ[X]) :
    energy (nodes a) (pairWeight w) (expand ℝ 2 q) = energy (fun i ↦ a i^2) w q := by
  rw [mass_eq,contract_expand 2 (by decide : 2 ≠ 0)]
  simp [expand_eq_comp_X_pow,eval_comp]

theorem minimize {s : ℕ} {a w : ι → ℝ} {p : ℝ[X]} (hn : ∀ i, 0 ≤ w i)
    (hm : minimizes s (nodes a) (pairWeight w) p) :
    minimizes (s/2) (fun i ↦ a i^2) w (contract 2 p) ∧
      (∀ i, w i ≠ 0 → p.eval (a i) = p.eval (-a i)) ∧
      energy (nodes a) (pairWeight w) p = energy (fun i ↦ a i^2) w (contract 2 p) := by
  let q := contract 2 p
  let d i := w i*((p.eval (a i)-p.eval (-a i))/2)^2
  have hd i : 0 ≤ d i := mul_nonneg (hn i) (sq_nonneg _)
  have he := hm.2 (expand ℝ 2 q) (expand_admissible (contract_admissible hm.1))
  rw [expand_mass,mass_eq] at he
  have hsum : (∑ i, d i) = 0 := le_antisymm (by simpa [q,d] using he) (Finset.sum_nonneg fun i _ ↦ hd i)
  have henergy : energy (nodes a) (pairWeight w) p = energy (fun i ↦ a i^2) w q := by
    rw [mass_eq,show (∑ i, w i*((p.eval (a i)-p.eval (-a i))/2)^2)=0 from hsum,add_zero]
  refine ⟨⟨contract_admissible hm.1, fun z hz ↦ ?_⟩,?_,henergy⟩
  · have h := hm.2 (expand ℝ 2 z) (expand_admissible hz)
    rwa [henergy,expand_mass] at h
  · intro i hi
    have hz : d i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hd j)).mp hsum i (Finset.mem_univ _)
    have he : ((p.eval (a i)-p.eval (-a i))/2)^2 = 0 := (mul_eq_zero.mp hz).resolve_left hi
    nlinarith [sq_eq_zero_iff.mp he]

theorem expand_minimize {s : ℕ} {a w : ι → ℝ} {q : ℝ[X]} (hn : ∀ i, 0 ≤ w i)
    (hm : minimizes (s/2) (fun i ↦ a i^2) w q) :
    minimizes s (nodes a) (pairWeight w) (expand ℝ 2 q) := by
  refine ⟨expand_admissible hm.1,?_⟩
  intro p hp
  rw [expand_mass,mass_eq]
  exact (hm.2 _ (contract_admissible hp)).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hn i) (sq_nonneg _)))

/-- Each pair keeps its initial choice of relative sign. For Hermitian
eigenspaces one chooses the unit directions of the initial projections,
which makes this sign positive. -/
theorem reduced_orbit {s : ℕ} {a : ι → ℝ} {y : ℕ → Bool × ι → ℝ} {p : ℕ → ℝ[X]}
    (r : SignedRun s (nodes a) y p)
    (he : ∀ i, (y 0 (false,i))^2=(y 0 (true,i))^2) :
    ∃ (e : ι → ℝ) (u : ℕ → ι → ℝ), (∀ i, e i^2=1) ∧
      SignedRun (s/2) (fun i ↦ a i^2) u (fun k ↦ contract 2 (p k)) ∧
      (∀ k i, y k (false,i) = u k i/Real.sqrt 2 ∧ y k (true,i) = e i*u k i/Real.sqrt 2) ∧
      ∀ k, energy (nodes a) (weights y k) (p k) = energy (fun i ↦ a i^2) (weights u k) (contract 2 (p k)) := by
  classical
  let e (i : ι) : ℝ := if y 0 (true,i)=y 0 (false,i) then 1 else -1
  have he' i : e i^2 = 1 := by by_cases h : y 0 (true,i)=y 0 (false,i) <;> simp [e,h]
  have hstart i : y 0 (true,i) = e i*y 0 (false,i) := by
    by_cases h : y 0 (true,i)=y 0 (false,i)
    · simp [e,h]
    · have hsq := he i
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with h' | h'
      · exact (h h').elim
      · simpa [e,h] using h'
  let u k (i : ι) := Real.sqrt 2*y k (false,i)
  have hu2 k i : weights u k i = 2*(y k (false,i))^2 := by
    simp [weights,u,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hw (k) (hv : ∀ i, y k (true,i) = e i*y k (false,i)) :
      weights y k = pairWeight (weights u k) := by
    funext ⟨b,i⟩
    cases b
    · change (y k (false,i))^2 = weights u k i / 2
      rw [hu2]; ring
    · change (y k (true,i))^2 = weights u k i / 2
      rw [hu2,hv,mul_pow,he',one_mul]; ring
  have hall k : ∀ i, y k (true,i) = e i*y k (false,i) := by
    induction k with
    | zero => exact hstart
    | succ k ih =>
      intro i
      have hhk := r.minimum k
      rw [hw k ih] at hhk
      have hz := (minimize (fun i ↦ sq_nonneg _) hhk).2.1 i
      rw [r.step k (true,i),r.step k (false,i),ih]
      by_cases hn : y k (false,i)=0
      · simp [hn]
      · have hn' : weights u k i ≠ 0 := by rw [hu2]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
        simp only [nodes,ite_true,Bool.false_eq_true,ite_false,←hz hn']; ring
  have hmin k := minimize (p := p k) (fun i ↦ show 0 ≤ weights u k i from sq_nonneg _) (hw k (hall k) ▸ r.minimum k)
  have henergy k : energy (nodes a) (weights y k) (p k) = energy (fun i ↦ a i^2) (weights u k) (contract 2 (p k)) :=
    (hw k (hall k)).symm ▸ (hmin k).2.2
  have hunit k : ∑ i, u k i^2 = 1 := by
    have hsum : ∑ bi : Bool × ι, weights y k bi = 1 := r.unit k
    rw [hw k (hall k),Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib] at hsum
    simpa [pairWeight,weights] using hsum
  refine ⟨e,u,he',⟨hunit,fun k ↦ (hmin k).1,fun k ↦ henergy k ▸ r.positive k,?_⟩,?_,henergy⟩
  · intro k i
    change Real.sqrt 2*y (k+1) (false,i) = _
    rw [r.step k (false,i),henergy]
    by_cases hn : y k (false,i)=0
    · simp [u,hn]
    · have hn' : weights u k i ≠ 0 := by rw [hu2]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
      have hval := contract_eval (p k) (a i)
      rw [←(hmin k).2.1 i hn'] at hval
      have he := show (contract 2 (p k)).eval ((a i)^2) = (p k).eval (a i) by linarith
      simp only [nodes,Bool.false_eq_true,ite_false,he,u]; ring
  · intro k i
    constructor
    · dsimp [u]; field_simp
    · rw [hall]; dsimp [u]; field_simp

end ForsytheKrylov.Opposite
