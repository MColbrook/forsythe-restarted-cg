module

public import Krylov.Normal
public import Krylov.NormalCircle

/-! # Real spectra with one conjugate pair and circular limit sets

The real nodes form a progression symmetric about 3/5. Conjugation reverses the
order of the factors in the product at the nonreal node, so its phase agrees
with the planar phase up to a sign.
-/

@[expose] public section
noncomputable section
open Finset Polynomial ComplexConjugate Filter Topology
open scoped BigOperators

namespace ForsytheKrylov.NormalFamily

open ForsytheKrylov.Normal

private theorem cardinal_product {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) (i : ι) :
    cardinal x i = ∏ j, if j = i then 1 else -(x j) / (x i - x j) := by
  rw [cardinal, Lagrange.basis, Polynomial.eval_prod]
  rw [← prod_erase_mul _ _ (mem_univ i), if_pos rfl, mul_one]
  apply prod_congr rfl
  intro j hj
  rw [if_neg (mem_erase.mp hj).1]
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

def realNode (m : ℕ) (i : Fin m) : ℝ :=
  3/5 + (2*(i.val : ℝ) + 1 - m) / (4*((m : ℝ)+1))

theorem realNode_pos (m : ℕ) (i : Fin m) : 0 < realNode m i := by
  unfold realNode
  have hm : (0 : ℝ) ≤ m := by positivity
  have hi : (0 : ℝ) ≤ i.val := by positivity
  field_simp
  linarith

theorem realNode_injective (m : ℕ) : Function.Injective (realNode m) := by
  intro i j h
  unfold realNode at h
  have hden : (4 : ℝ)*((m : ℝ)+1) ≠ 0 := by positivity
  have hh := (div_left_inj' hden).mp (add_left_cancel h)
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

theorem realNode_rev (m : ℕ) (i : Fin m) : realNode m i.rev = 6/5 - realNode m i := by
  have hrev : (i.rev.val : ℝ) + i.val + 1 = m := by
    exact_mod_cast (show i.rev.val + i.val + 1 = m by have := i.isLt; simp [Fin.rev]; omega)
  unfold realNode
  field_simp
  linarith

abbrev Index (m : ℕ) := Bool ⊕ Fin m

def nodes (m : ℕ) : Index m → ℂ
  | .inl false => NormalCircle.eigenvalue
  | .inl true => conj NormalCircle.eigenvalue
  | .inr i => ↑(realNode m i)

theorem nodes_injective (m : ℕ) : Function.Injective (nodes m) := by
  intro i j he
  cases i with
  | inl b =>
    cases j with
    | inl c =>
      have hi := congrArg Complex.im he
      cases b <;> cases c <;> try rfl
      all_goals norm_num [nodes, NormalCircle.eigenvalue] at hi
    | inr t =>
      exfalso
      have := congrArg Complex.im he
      cases b <;> norm_num [nodes, NormalCircle.eigenvalue] at this
  | inr t =>
    cases j with
    | inl b =>
      exfalso
      have := congrArg Complex.im he
      cases b <;> norm_num [nodes, NormalCircle.eigenvalue] at this
    | inr q =>
      congr 1
      exact realNode_injective m (Complex.ofReal_injective he)

theorem nodes_nonzero (m : ℕ) (i : Index m) : nodes m i ≠ 0 := by
  cases i with
  | inl b =>
    intro hz
    have := congrArg Complex.re hz
    cases b <;> norm_num [nodes, NormalCircle.eigenvalue] at this
  | inr i => exact Complex.ofReal_ne_zero.mpr (realNode_pos m i).ne'

def exchange (m : ℕ) : Index m ≃ Index m :=
  Equiv.sumCongr (Equiv.swap false true) (Equiv.refl _)

private theorem exchange_node (m : ℕ) (i : Index m) :
    nodes m (exchange m i) = conj (nodes m i) := by
  cases i with
  | inl b => cases b <;> simp [exchange, nodes, Equiv.swap_apply_def]
  | inr r => change (↑(realNode m r) : ℂ) = conj (↑(realNode m r)); simp

theorem cardinal_exchange (m : ℕ) (i : Index m) :
    cardinal (nodes m) (exchange m i) = conj (cardinal (nodes m) i) := by
  rw [cardinal_product, cardinal_product, map_prod]
  rw [← (exchange m).prod_comp]
  apply prod_congr rfl
  intro j _
  simp only [Equiv.apply_eq_iff_eq, exchange_node]
  split_ifs <;> simp

theorem real_cardinal (m : ℕ) (i : Fin m) : (cardinal (nodes m) (.inr i)).im = 0 := by
  have h := congrArg Complex.im (cardinal_exchange m (.inr i))
  change (cardinal (nodes m) (.inr i)).im = _ at h
  simp only [Complex.conj_im] at h
  linarith

def nodeDen (m : ℕ) : ℂ := ∏ j : Fin m, (NormalCircle.eigenvalue - ↑(realNode m j))

private theorem nodeDen_ne (m : ℕ) : nodeDen m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hz
  have hh := congrArg Complex.im (sub_eq_zero.mp hz)
  norm_num [NormalCircle.eigenvalue] at hh

private theorem nodeDen_conj (m : ℕ) : conj (nodeDen m) = (-1 : ℂ)^m * nodeDen m := by
  have h (i : Fin m) : conj (NormalCircle.eigenvalue - ↑(realNode m i)) =
      -(NormalCircle.eigenvalue - ↑(realNode m i.rev)) := by
    rw [realNode_rev]
    apply Complex.ext <;> simp [NormalCircle.eigenvalue] <;> ring
  unfold nodeDen
  rw [map_prod]
  calc
    _ = ∏ i : Fin m, (-1 : ℂ) * (NormalCircle.eigenvalue - ↑(realNode m i.rev)) :=
      prod_congr rfl fun i _ => (h i).trans (neg_one_mul _).symm
    _ = _ := ?_
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  exact Equiv.prod_comp (Fin.revPerm (n := m))
    (fun i : Fin m => NormalCircle.eigenvalue - (↑(realNode m i) : ℂ))

def nodeNum (m : ℕ) : ℝ := ∏ j : Fin m, -(realNode m j)

private theorem nodeNum_ne (m : ℕ) : nodeNum m ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (realNode_pos m j).ne'

def baseCardinal : ℂ := -(conj NormalCircle.eigenvalue) /
  (NormalCircle.eigenvalue - conj NormalCircle.eigenvalue)

theorem cardinal_plus (m : ℕ) : cardinal (nodes m) (.inl false) =
    baseCardinal * (↑(nodeNum m) / nodeDen m) := by
  rw [cardinal_product, Fintype.prod_sum_type]
  simp only [Fintype.prod_bool, Sum.inl.injEq, reduceCtorEq, if_true, if_false, mul_one,
    one_mul, nodes, ← Finset.prod_div_distrib]
  simp [baseCardinal, nodeNum, nodeDen]

private theorem phase_base : phase baseCardinal = (↑(NormalCircle.rotation^2) : ℂ) := by
  rw [pow_two, Circle.coe_mul]
  apply Complex.ext <;> norm_num [phase, baseCardinal, NormalCircle.rotation,
    NormalCircle.eigenvalue, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

theorem phase_plus (m : ℕ) :
    phase (cardinal (nodes m) (.inl false)) =
      (-1 : ℂ)^m * (↑(NormalCircle.rotation^2) : ℂ) := by
  rw [← phase_base, cardinal_plus]
  have hd := nodeDen_ne m
  have hn : (↑(nodeNum m) : ℂ) ≠ 0 := by exact_mod_cast nodeNum_ne m
  have hb : baseCardinal ≠ 0 := by
    have h := cardinal_ne_zero (nodes m) (nodes_injective m) (nodes_nonzero m) (.inl false)
    rw [cardinal_plus] at h
    exact left_ne_zero_of_mul h
  have hsign : ((-1 : ℂ)^m)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp only [phase, map_mul, map_div₀, Complex.conj_ofReal, nodeDen_conj]
  field_simp [hn, hd, hb]
  linear_combination -hsign

def turn (m : ℕ) : Circle := (-1)^m * NormalCircle.rotation^2

theorem coe_turn (m : ℕ) : (↑(turn m) : ℂ) = (-1 : ℂ)^m * ↑(NormalCircle.rotation^2) := by
  unfold turn
  rw [Circle.coe_mul]
  congr 1

private theorem turn_subseq (m : ℕ) (v : Circle) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun k => turn m ^ f k) atTop (𝓝 v) := by
  have hre : (((NormalCircle.rotation^2 : Circle) : ℂ)).re = (7/25 : ℝ) := by
    rw [pow_two, Circle.coe_mul]
    norm_num [NormalCircle.rotation, Complex.mul_re]
  rcases Nat.even_or_odd m with he | ho
  · apply NormalCircle.circle_subseq _ _ (7/25) _ (by norm_num)
    rw [coe_turn, he.neg_one_pow, one_mul, hre]
    norm_num
  · apply NormalCircle.circle_subseq _ _ (-7/25) _ (by norm_num)
    rw [coe_turn, ho.neg_one_pow, neg_one_mul, Complex.neg_re, hre]
    norm_num

private theorem phase_negative (m : ℕ) :
    phase (cardinal (nodes m) (.inl true)) = conj (↑(turn m) : ℂ) := by
  have he := cardinal_exchange m (.inl false)
  change cardinal (nodes m) (.inl true) = _ at he
  rw [he, coe_turn, ← phase_plus]
  simp [phase]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real two-plane rotation and its conjugate action in the two complex components. -/
def circleMap {m : ℕ} (u : Index m → E) (z : Circle) : Index m → E
  | .inl false => (z : ℂ) • u (.inl false)
  | .inl true => conj (z : ℂ) • u (.inl true)
  | .inr i => u (.inr i)

theorem circleMap_continuous {m : ℕ} (u : Index m → E) : Continuous (circleMap u) := by
  apply continuous_pi
  intro i
  cases i with
  | inl b => cases b <;> simp only [circleMap] <;> fun_prop
  | inr i => exact continuous_const

theorem circleMap_injective {m : ℕ} (u : Index m → E) (hu : u (.inl false) ≠ 0) :
    Function.Injective (circleMap u) := by
  intro a b hab
  apply Circle.ext
  have hh := congrFun hab (.inl false)
  have hz : ((a : ℂ)-(b : ℂ)) • u (.inl false) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hu)

theorem circle_limit_set (m : ℕ) (r : ℕ → Index m → E) (p : ℕ → ℂ[X])
    (hr : IsSpectralRun (nodes m) r p) (hr0 : ∀ i, r 0 i ≠ 0) (j : ℕ) :
    {y | ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun k => direction (r (2*f k+j))) atTop (𝓝 y)} =
        Set.range (circleMap (direction (r j))) := by
  have he (k : ℕ) : direction (r (2*k+j)) = circleMap (direction (r j)) (turn m ^ k) := by
    funext i
    rw [run_phase_power (nodes m) (nodes_injective m) (nodes_nonzero m) r p hr hr0]
    have hpow (z : Circle) : (↑(z^k) : ℂ) = (z : ℂ)^k := map_pow Circle.coeHom z k
    cases i with
    | inl b =>
      cases b
      · simp only [circleMap, phase_plus, ← coe_turn, hpow]
      · simp only [circleMap, phase_negative, hpow, map_pow]
    | inr i =>
      simp [circleMap, (phase_eq_one_iff _ (cardinal_ne_zero _ (nodes_injective m)
        (nodes_nonzero m) _)).mpr (real_cardinal m i)]
  ext y
  constructor
  · rintro ⟨f, _, hf⟩
    obtain ⟨z, _, g, hg, hlim⟩ := isCompact_univ.isSeqCompact
      (x := fun k => turn m ^ f k) (fun _ => Set.mem_univ _)
    refine ⟨z, tendsto_nhds_unique ((circleMap_continuous _).continuousAt.tendsto.comp hlim) ?_⟩
    have ht := hf.comp hg.tendsto_atTop
    simpa only [Function.comp_apply, he, Function.comp_def] using ht
  · rintro ⟨z, rfl⟩
    obtain ⟨f, hf, hlim⟩ := turn_subseq m z
    refine ⟨f, hf, ?_⟩
    simpa only [he, Function.comp_def] using
      ((circleMap_continuous (direction (r j))).continuousAt.tendsto.comp hlim)

end ForsytheKrylov.NormalFamily
