module

public import RestartedCG.CompactRestrictedWeightShadowStatement
public import RestartedCG.UnipotentBlockBranches
public import RestartedCG.RestrictedWeightShadow
public import RestartedCG.BlockTracking

@[expose] public section


open Filter Set
open scoped BigOperators NNReal Topology

namespace ForsytheCG

private theorem subsequenceLimit_tail_iff {X : Type*} [TopologicalSpace X]
    (f : ℕ → X) (N : ℕ) (p : X) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ f (φ k)) atTop (𝓝 p)) ↔
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ f (N + φ k)) atTop (𝓝 p)) := by
  constructor
  · rintro ⟨φ, hφ, hp⟩
    have hφge (k : ℕ) : k ≤ φ k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ (Nat.lt_succ_self k)))
    let ψ (k : ℕ) := φ (N + k) - N
    have hge (k : ℕ) : N ≤ φ (N + k) := (Nat.le_add_right N k).trans (hφge (N + k))
    have hψ : StrictMono ψ := by
      intro a b hab
      have hlt := hφ (Nat.add_lt_add_left hab N)
      have ha := hge a
      dsimp only [ψ]
      omega
    have hEq (k : ℕ) : N + ψ k = φ (N + k) := by
      dsimp only [ψ]
      have hk := hge k
      omega
    have hshift : Tendsto (fun k : ℕ ↦ N + k) atTop atTop := by
      simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
    exact ⟨ψ, hψ, by simpa only [Function.comp_def, hEq] using hp.comp hshift⟩
  · rintro ⟨φ, hφ, hp⟩
    exact ⟨fun k ↦ N + φ k, fun _ _ hab ↦ Nat.add_lt_add_left (hφ hab) N, hp⟩

theorem compactRestrictedWeightShadow.{u} : CompactRestrictedWeightShadow.{u} := by
  intro ι _ E _ _ _ _ G w x P A L K C θ hP hNear hDer hL hK hsum hPos hRatio hC hθ hθ1 hDef
  have hNorm (p : E) (hp : p ∈ P) : ‖A p‖₊ ≤ L + 1 := by
    apply NNReal.coe_le_coe.mp
    have hBound : ‖fderiv ℝ G p‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
    rw [(hDer p hp).2.1.hasFDerivAt.fderiv] at hBound
    change ‖A p‖ ≤ ((L + 1 : NNReal) : ℝ)
    rw [NNReal.coe_add, NNReal.coe_one]
    calc
      ‖A p‖ = ‖(1 + A p) - 1‖ := by simp
      _ ≤ ‖1 + A p‖ + ‖(1 : E →L[ℝ] E)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hBound (by simp)
  obtain ⟨l, hl, hSmall, U, r, hU, hPU, hr, hLocal⟩ :=
    unipotentBlockBranches E G A P (L + 1) θ hP hθ.le hθ1
      (fun p hp ↦ ⟨(hDer p hp).1, (hDer p hp).2.1, (hDer p hp).2.2, hNorm p hp⟩)
  let M : NNReal := 1 + l * (L + 1) +
    ((l : NNReal) * (l + 1) / 2) * (L + 1) ^ 2
  let m : ℝ := (2 * M : NNReal)
  let ρ := θ ^ l
  let Cₗ := C * blockErrorGrowth (L : ℝ) l
  let R := m * Cₗ / (1 - m * ρ)
  have hρ : 0 ≤ ρ := pow_nonneg hθ.le l
  have hρ1 : ρ ≤ 1 := pow_le_one₀ hθ.le hθ1.le
  have hsmall : m * ρ < 1 := by simpa only [m, NNReal.coe_mul, NNReal.coe_ofNat] using hSmall
  have hm : 0 ≤ m := NNReal.coe_nonneg _
  have hGeom : Tendsto (fun n : ℕ ↦ (R * ρ + Cₗ) * θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := R * ρ + Cₗ)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)
  obtain ⟨nU, hnU⟩ := eventually_atTop.mp (hNear U hU hPU)
  obtain ⟨nr, hnr⟩ := eventually_atTop.mp (hGeom.eventually_lt_const hr)
  let N₀ := max nU nr
  let y (n : ℕ) := x (N₀ + n)
  let C' := C * θ ^ N₀
  let Cₗ' := C' * blockErrorGrowth (L : ℝ) l
  let R' := m * Cₗ' / (1 - m * ρ)
  have hC' : 0 ≤ C' := mul_nonneg hC (pow_nonneg hθ.le N₀)
  have hCₗ' : 0 ≤ Cₗ' := mul_nonneg hC'
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg (NNReal.coe_nonneg L) j)
  have hR' : 0 ≤ R' := div_nonneg (mul_nonneg hm hCₗ') (sub_nonneg.mpr hsmall.le)
  have hCeq : Cₗ' = Cₗ * θ ^ N₀ := by dsimp only [Cₗ', C', Cₗ]; ring
  have hReq : R' = R * θ ^ N₀ := by
    dsimp only [R', R]
    rw [hCeq]
    simp only [div_eq_mul_inv]
    ring
  have hDef' (n : ℕ) : dist (G (y n)) (y (n + 1)) ≤ C' * θ ^ n := by
    simp only [y, C', mul_assoc, ← pow_add]
    exact hDef (N₀ + n)
  let F := G^[l]
  have hBlock (j : ℕ) : dist (F (y (j * l))) (y ((j + 1) * l)) ≤ Cₗ' * ρ ^ j := by
    dsimp only [F, ρ]
    rw [Nat.add_mul, one_mul, ← pow_mul, Nat.mul_comm l j]
    exact finiteBlockDefectFromStepDefect E G y l L C' θ (NNReal.coe_nonneg L) hC' hθ.le hθ1.le
      (fun n k _ ↦ hL.dist_le_mul ((G^[k]) (y n)) (y (n + k))) hDef' (j * l)
  have hCenter (j : ℕ) : y (j * l) ∈ U :=
    hnU _ ((le_max_left nU nr).trans (Nat.le_add_right N₀ (j * l)))
  choose inv hLeft hRight hInvLip using fun j ↦ hLocal (y (j * l)) (hCenter j)
  have hBranch (j : ℕ) (v : E)
      (hv : dist v (y ((j + 1) * l)) ≤ R' * ρ ^ (j + 1)) :
      F (inv j v) = v ∧ dist (inv j v) (y (j * l)) ≤ m * dist v (F (y (j * l))) := by
    have hBall : v ∈ Metric.closedBall (F (y (j * l))) r := by
      apply Metric.mem_closedBall.mpr
      calc
        _ ≤ dist v (y ((j + 1) * l)) + dist (F (y (j * l))) (y ((j + 1) * l)) := dist_triangle_right _ _ _
        _ ≤ R' * ρ ^ (j + 1) + Cₗ' * ρ ^ j := add_le_add hv (hBlock j)
        _ = (R' * ρ + Cₗ') * ρ ^ j := by rw [pow_succ]; ring
        _ ≤ R' * ρ + Cₗ' :=
          mul_le_of_le_one_right (add_nonneg (mul_nonneg hR' hρ) hCₗ')
            (pow_le_one₀ hρ hρ1)
        _ = (R * ρ + Cₗ) * θ ^ N₀ := by rw [hReq, hCeq]; ring
        _ ≤ r := (hnr N₀ (le_max_right nU nr)).le
    have hBall₀ : F (y (j * l)) ∈ Metric.closedBall (F (y (j * l))) r :=
      Metric.mem_closedBall_self hr.le
    have hLeft' : inv j (F (y (j * l))) = y (j * l) := hLeft j
    exact ⟨hRight j v hBall, by
      simpa only [hLeft'] using (hInvLip j).dist_le_mul v hBall (F (y (j * l))) hBall₀⟩
  have hshift : Tendsto (fun n : ℕ ↦ N₀ + n) atTop atTop := by
    simpa only [Nat.add_comm N₀] using tendsto_add_atTop_nat N₀
  have hRatio' (i : ι) : Tendsto (fun n ↦ w (y (n + 1)) i / w (y n) i) atTop (𝓝 1) := by
    change Tendsto ((fun n ↦ w (x (n + 1)) i / w (x n) i) ∘ fun n ↦ N₀ + n) atTop (𝓝 1)
    exact (hRatio i).comp hshift
  obtain ⟨z, n, B, hB, hTrace, hMass, hLimits⟩ :=
    restrictedWeightShadow ι E G w y inv l L C' m K θ hL.continuous
      (Nat.succ_le_iff.mp hl) (NNReal.coe_nonneg _) hC' hm (NNReal.coe_nonneg _)
      hθ hθ1 hsmall hsum
      (fun z z' i ↦ by simpa only [Real.dist_eq] using (hK i).dist_le_mul z z')
      (fun n i ↦ hPos (N₀ + n) i) hRatio'
      (fun n v ↦ hL.dist_le_mul v (y n)) hDef' hBranch
  refine ⟨z, N₀ + n, B, hB, fun k ↦ ?_, hMass, fun p ↦ ?_⟩
  · simpa only [y, Nat.add_assoc] using hTrace k
  · exact (subsequenceLimit_tail_iff (fun n ↦ w (x n)) N₀ p).trans (hLimits p)

end ForsytheCG
