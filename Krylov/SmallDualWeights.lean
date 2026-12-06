module
public import Krylov.SmallDualWeightsContract
public import Krylov.ArnoldiCompress
public import Krylov.ArnoldiWitness

/-! Lift an orbit of probability weights to a signed monic polynomial orbit.
The finite spectral convergence theorem then applies after shifting the nodes. -/
@[expose] public section
noncomputable section
namespace ForsytheKrylov.SmallDualWeights
open Polynomial Filter
open scoped Topology

theorem smallDualWeights : SmallDualWeightsContract.SmallDualWeights := by
  classical
  intro X s hs hXs hd w P hw hsum hP horth hstep
  let H k := SmallDualWeightsContract.energy X (w k) (P k)
  have hpos k : 0 < H k := by
    have hn : 0 ≤ H k := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hw _ _) (sq_nonneg _))
    refine lt_of_le_of_ne hn ?_
    intro h
    have hz (i : X) : w (k+1) i = 0 := by
      rw [hstep]
      change _ / H k = 0
      rw [← h, div_zero]
    have hS := hsum (k+1)
    simp only [hz,Finset.sum_const_zero] at hS
    norm_num at hS
  let y : ℕ → X → ℝ := Nat.rec (fun x ↦ Real.sqrt (w 0 x))
    (fun k b x ↦ (P k).eval x.val * b x / Real.sqrt (H k))
  have hy (k : ℕ) (x : X) : (y k x)^2 = w k x := by
    induction k with
    | zero => exact Real.sq_sqrt (hw _ _)
    | succ k ih =>
      change ((P k).eval x.val * y k x / Real.sqrt (H k))^2 = w (k+1) x
      rw [div_pow,mul_pow,Real.sq_sqrt (hpos _).le,ih,hstep]
      change _ / H k = _ / H k
      ring
  have he (k : ℕ) : Hermitian.energy (fun x : X ↦ x.val) (fun i ↦ (y k i)^2) (P k) = H k := by
    simp only [Hermitian.energy,H,SmallDualWeightsContract.energy,hy]
  have run : Arnoldi.MonicRun s (fun x : X ↦ x.val) y P := by
    refine ⟨?_,?_,?_,?_⟩
    · intro k
      simpa only [hy] using (show ∑ x : X, w k x = 1 from hsum k)
    · intro k
      simp only [hy]
      exact Arnoldi.orthogonal_monic_minimum (hw k) (hP k).1 (hP k).2 (horth k)
    · intro k
      rw [he]
      exact hpos k
    · intro k x
      rw [he]
  have hout : ¬(4 ≤ s ∧ s+4 ≤ Fintype.card X) := by
    rw [Fintype.card_coe]
    omega
  intro j
  obtain ⟨v,hv⟩ := Arnoldi.finite_parity hs hout run j
  refine ⟨fun x ↦ (v x)^2, tendsto_pi_nhds.mpr ?_⟩
  intro x
  simpa only [hy] using (tendsto_pi_nhds.mp hv x).pow 2

#print axioms smallDualWeights
end ForsytheKrylov.SmallDualWeights
