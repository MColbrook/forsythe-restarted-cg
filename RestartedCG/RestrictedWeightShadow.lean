module

public import RestartedCG.RestrictedWeightShadowStatement
public import RestartedCG.BackwardOrbit
public import RestartedCG.BlockTracking
public import RestartedCG.GeometricPositivity

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

theorem restrictedWeightShadow.{u} : RestrictedWeightShadow.{u} := by
  intro ι _ E _ _ G w x inv l L C M K θ hG hl hL hC hM hK hθ hθ1 hsmall
    hsum hwLip hwPositive hRatio hLip hdef F ρ Cₗ A hInv
  have hρ : 0 < ρ := pow_pos hθ l
  have hCₗ : 0 ≤ Cₗ :=
    mul_nonneg hC (Finset.sum_nonneg fun j _ ↦ pow_nonneg hL j)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hM hCₗ) (sub_nonneg.mpr hsmall.le)
  have hb (j : ℕ) : dist (F (x (j * l))) (x ((j + 1) * l)) ≤ Cₗ * ρ ^ j := by
    dsimp only [ρ]
    rw [Nat.add_mul, one_mul, ← pow_mul, Nat.mul_comm l j]
    exact finiteBlockDefectFromStepDefect E G x l L C θ hL hC hθ.le hθ1.le
      (fun n k _ ↦ hLip (n + k) ((G^[k]) (x n))) hdef (j * l)
  have hinverse (j : ℕ) (z : E) (hz : dist z (x ((j + 1) * l)) ≤ A * ρ ^ (j + 1)) :
      F (inv j z) = z ∧
        dist (inv j z) (x (j * l)) ≤ M * (dist z (x ((j + 1) * l)) + Cₗ * ρ ^ j) := by
    obtain ⟨hInvEq, hInvLip⟩ := hInv j z hz
    refine ⟨hInvEq, hInvLip.trans (mul_le_mul_of_nonneg_left ?_ hM)⟩
    exact (dist_triangle z (x ((j + 1) * l)) (F (x (j * l)))).trans
      (add_le_add le_rfl (by rw [dist_comm]; exact hb j))
  obtain ⟨y, hy⟩ := backwardOrbitFromInverseBounds E F (fun j ↦ x (j * l))
    inv M Cₗ ρ (hG.iterate l) hM hCₗ hρ hsmall hinverse
  obtain ⟨B₀, hB₀, htrack⟩ :=
    geometricTrackingBetweenBlocks E G x y l L C A θ hl hL hC hA hθ hθ1.le
      (fun n ↦ hLip n ((G^[n]) y)) hdef hy
  have hp (i : ι) : ∀ᶠ n in atTop, 0 < w ((G^[n]) y) i := by
    apply (geometricErrorPreservesPositivity (fun n ↦ w (x n) i) θ hθ.le hθ1
      (fun n ↦ hwPositive n i) (hRatio i)).2 (fun n ↦ w ((G^[n]) y) i) (K * B₀)
    exact Eventually.of_forall fun n ↦ (hwLip ((G^[n]) y) (x n) i).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (htrack n) hK)
  choose Ni hNi using fun i ↦ eventually_atTop.mp (hp i)
  let N := Finset.univ.sup Ni
  let z := (G^[N]) y
  let B := B₀ * θ ^ N
  have hiter (n : ℕ) : (G^[n]) z = (G^[N + n]) y := by
    rw [Nat.add_comm N n, Function.iterate_add_apply]
  have hclose (n : ℕ) : dist ((G^[n]) z) (x (N + n)) ≤ B * θ ^ n := by
    rw [hiter, show B * θ ^ n = B₀ * θ ^ (N + n) by rw [pow_add]; exact mul_assoc _ _ _]
    exact htrack (N + n)
  refine ⟨z, N, B, mul_nonneg hB₀ (pow_nonneg hθ.le N), hclose,
    fun n ↦ ⟨hsum _, fun i ↦ ?_⟩, ?_⟩
  · rw [hiter]
    exact hNi i _ ((Finset.le_sup (f := Ni) (Finset.mem_univ i)).trans (Nat.le_add_right N n))
  have hcoord (i : ι) :
      Tendsto (fun n ↦ dist (w ((G^[n]) z) i) (w (x (N + n)) i)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ (K * B) * θ ^ n) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · rw [Real.dist_eq, mul_assoc]
      exact (hwLip ((G^[n]) z) (x (N + n)) i).trans
        (mul_le_mul_of_nonneg_left (hclose n) hK)
    · simpa using (tendsto_const_nhds (x := K * B)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)
  have hsame (φ : ℕ → ℕ) (hφ : StrictMono φ) (p : ι → ℝ) :
      Tendsto (fun k ↦ w (x (N + φ k))) atTop (𝓝 p) ↔
      Tendsto (fun k ↦ w ((G^[φ k]) z)) atTop (𝓝 p) := by
    simp only [tendsto_pi_nhds]
    constructor
    · intro h i
      have hNear := (hcoord i).comp hφ.tendsto_atTop
      have hP := tendsto_iff_dist_tendsto_zero.mp (h i)
      have hBound := hNear.add hP
      rw [add_zero] at hBound
      exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ dist_triangle _ _ _) hBound)
    · intro h i
      have hNear := (hcoord i).comp hφ.tendsto_atTop
      have hP := tendsto_iff_dist_tendsto_zero.mp (h i)
      have hBound := hNear.add hP
      rw [add_zero] at hBound
      exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun k ↦ by
            change dist (w (x (N + φ k)) i) (p i) ≤
              dist (w ((G^[φ k]) z) i) (w (x (N + φ k)) i) +
                dist (w ((G^[φ k]) z) i) (p i)
            rw [show dist (w ((G^[φ k]) z) i) (w (x (N + φ k)) i) =
              dist (w (x (N + φ k)) i) (w ((G^[φ k]) z) i) from dist_comm _ _]
            exact dist_triangle _ _ _) hBound)
  intro p
  constructor
  · rintro ⟨φ, hφ, hlim⟩
    have hφ_ge (n : ℕ) : n ≤ φ n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ (Nat.lt_succ_self n)))
    let ψ (k : ℕ) := φ (N + k) - N
    have hN (k : ℕ) : N ≤ φ (N + k) := (Nat.le_add_right N k).trans (hφ_ge (N + k))
    have hψ : StrictMono ψ := by
      intro a b hab
      have hlt := hφ (Nat.add_lt_add_left hab N)
      dsimp only [ψ]
      have ha := hN a
      omega
    refine ⟨ψ, hψ, (hsame ψ hψ p).mp ?_⟩
    have hShift : Tendsto (fun k : ℕ ↦ N + k) atTop atTop :=
      (show StrictMono fun k : ℕ ↦ N + k from fun _ _ h ↦ Nat.add_lt_add_left h N).tendsto_atTop
    have hEq (k : ℕ) : N + ψ k = φ (N + k) := by
      dsimp only [ψ]
      have hk := hN k
      omega
    simpa only [Function.comp_def, hEq] using hlim.comp hShift
  · rintro ⟨φ, hφ, hlim⟩
    refine ⟨fun k ↦ N + φ k, fun _ _ hab ↦ Nat.add_lt_add_left (hφ hab) N, ?_⟩
    exact (hsame φ hφ p).mpr hlim

end ForsytheCG
