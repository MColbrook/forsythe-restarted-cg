module

public import RestartedCG.QuarticExampleAffineRatioJetStatement
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

theorem prescribedAffineRatioFirstJet : PrescribedAffineRatioFirstJet := by
  intro nodes a w W r s K dw dW dr ds dK hne hw hW hr hs hK hr0 hs0 hK0 hmass hcancel
    hMass hmodel
  have hEntry (i : Fin 6) :
      dW i - dw i = dK * w 0 i + 2 * (dr - ds) * (w 0 i / (nodes i - a)) := by
    let u := fun t ↦ (nodes i - s t) / (nodes i - r t)
    have hu0 : u 0 = 1 := by simp only [u, hr0, hs0, div_self (hne i)]
    have hden : nodes i - r 0 ≠ 0 := by simpa only [hr0] using hne i
    have hu : HasDerivAt u ((dr - ds) / (nodes i - a)) 0 := by
      have hh := ((hasDerivAt_const (0 : ℝ) (nodes i)).sub hs).div
        ((hasDerivAt_const (0 : ℝ) (nodes i)).sub hr) hden
      apply hh.congr_deriv
      simp only [Pi.sub_apply, hr0, hs0, zero_sub]
      field_simp [hne i] <;> ring
    have hCalc := ((hw i).mul hK).mul (hu.pow 2)
    have hFun : (fun t ↦ W t i) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ w t i * K t * u t ^ 2) :=
      hmodel.mono (fun t ht ↦ ht i)
    have hActual := hCalc.congr_of_eventuallyEq hFun
    have h := (hW i).unique hActual
    simp only [Pi.pow_apply, Pi.mul_apply, hK0, hu0, one_pow, mul_one, Nat.cast_ofNat] at h
    rw [h]
    ring
  have hSum (f : ℝ → Fin 6 → ℝ) (d : Fin 6 → ℝ)
      (hd : ∀ i, HasDerivAt (fun t ↦ f t i) (d i) 0) (u : Finset (Fin 6)) :
      HasDerivAt (fun t ↦ ∑ i ∈ u, f t i) (∑ i ∈ u, d i) 0 := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | @insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      change HasDerivAt ((fun t ↦ f t i) + fun t ↦ ∑ j ∈ u, f t j) (d i + ∑ j ∈ u, d j) 0
      exact (hd i).add ih
  have hSumOut := hSum W dW hW Finset.univ
  have hSumIn := hSum w dw hw Finset.univ
  have hMassEq : (∑ i, dW i) = ∑ i, dw i := hSumOut.unique (hSumIn.congr_of_eventuallyEq hMass)
  have hKzero : dK = 0 := by
    have hS : ∑ i, (dW i - dw i) = 0 := by rw [Finset.sum_sub_distrib, hMassEq, sub_self]
    have hsum : (∑ i, (dW i - dw i)) =
        dK * (∑ i, w 0 i) + 2 * (dr - ds) * (∑ i, w 0 i / (nodes i - a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ hEntry i)
    rw [hsum, hmass, hcancel, mul_one, mul_zero, add_zero] at hS
    exact hS
  refine ⟨2 * (ds - dr), fun i ↦ ?_⟩
  have h := hEntry i
  rw [hKzero, zero_mul, zero_add] at h
  calc
    _ = dw i + (dW i - dw i) := by ring
    _ = _ := by rw [h]; ring

end ForsytheCG