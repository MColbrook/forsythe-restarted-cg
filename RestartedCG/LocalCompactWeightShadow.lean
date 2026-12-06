module

public import RestartedCG.LocalCompactWeightShadowStatement
public import RestartedCG.LipschitzExtensionNearCompact
public import RestartedCG.CompactRestrictedWeightShadow

@[expose] public section


open Filter Set
open scoped BigOperators NNReal Topology

namespace RestartedCG

theorem localCompactWeightShadow.{u} : LocalCompactWeightShadow.{u,0} := by
  intro ι _ κ _ _ G w x P U₀ K C θ hP hU₀ hPU₀ hNear hReg hwLip hwSum hwPos hRatio hC hθ hθ1 hDef
  let V := κ → ℝ
  obtain ⟨U₁, L, F, hU₁, hPU₁, hFLip, hEq₁⟩ :=
    lipschitzExtensionNearCompact V G P hP (fun p hp ↦ (hReg p hp).1)
  let U := U₁ ∩ U₀
  have hU : IsOpen U := hU₁.inter hU₀
  have hPU : P ⊆ U := fun p hp ↦ ⟨hPU₁ hp, hPU₀ hp⟩
  have hEq : EqOn G F U := hEq₁.mono inter_subset_left
  obtain ⟨Q, hQ, hPQ, hQU⟩ := exists_compact_between hP hU hPU
  obtain ⟨δ, hδ, hQδ⟩ := hQ.exists_thickening_subset_open hU hQU
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hNear (interior Q) isOpen_interior hPQ)
  let y (n : ℕ) := x (N₀ + n)
  let C' := C * θ ^ N₀
  have hyQ (n : ℕ) : y n ∈ Q := interior_subset (hN₀ _ (Nat.le_add_right N₀ n))
  have hShift : Tendsto (fun n : ℕ ↦ N₀ + n) atTop atTop := by
    simpa only [Nat.add_comm N₀] using tendsto_add_atTop_nat N₀
  have hNearY (U : Set V) (hU : IsOpen U) (hPU : P ⊆ U) : ∀ᶠ n in atTop, y n ∈ U :=
    hShift.eventually (hNear U hU hPU)
  have hRat (i : ι) : Tendsto (fun n ↦ w (y (n + 1)) i / w (y n) i) atTop (𝓝 1) := by
    change Tendsto ((fun n ↦ w (x (n + 1)) i / w (x n) i) ∘ fun n ↦ N₀ + n) atTop (𝓝 1)
    exact (hRatio i).comp hShift
  have hDefY (n : ℕ) : dist (F (y n)) (y (n + 1)) ≤ C' * θ ^ n := by
    rw [← hEq (hQU (hyQ n))]
    simpa only [y, C', pow_add, ← mul_assoc, Nat.add_assoc] using hDef (N₀ + n)
  let A (p : V) := fderiv ℝ G p - 1
  have hDer (p : V) (hp : p ∈ P) :
      F p = p ∧ HasStrictFDerivAt F (1 + A p) p ∧ (A p) ^ 3 = 0 := by
    obtain ⟨hD, hfix, hCube⟩ := hReg p hp
    refine ⟨(hEq (hPU hp)).symm.trans hfix, ?_, hCube⟩
    have hGerm : G =ᶠ[𝓝 p] F := by
      filter_upwards [hU.mem_nhds (hPU hp)] with v hv
      exact hEq hv
    have heq : 1 + A p = fderiv ℝ G p := by dsimp only [A]; abel
    rw [heq]
    exact (hD.hasStrictFDerivAt (by decide : (1 : WithTop ℕ∞) ≠ 0)).congr_of_eventuallyEq hGerm
  obtain ⟨z, N₁, B, hB, hClose, hProb, _⟩ :=
    ForsytheCG.compactRestrictedWeightShadow ι V F w y P A L K C' θ hP hNearY hDer hFLip
      hwLip hwSum (fun n i ↦ hwPos (N₀ + n) i) hRat
      (mul_nonneg hC (pow_nonneg hθ.le N₀)) hθ hθ1 hDefY
  have hDecay : Tendsto (fun n : ℕ ↦ B * θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := B)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hDecay.eventually_lt_const hδ)
  have hIn (n : ℕ) : (F^[N₂ + n]) z ∈ U := by
    apply hQδ
    exact Metric.mem_thickening_iff.mpr ⟨y (N₁ + (N₂ + n)), hyQ _, (hClose _).trans_lt
      (hN₂ (N₂ + n) (Nat.le_add_right N₂ n))⟩
  let z' := (F^[N₂]) z
  have hAgree (n : ℕ) : (G^[n]) z' = (F^[N₂ + n]) z := by
    induction n with
    | zero => simp [z']
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.add_succ, Function.iterate_succ_apply', ih, hEq (hIn n)]
  refine ⟨z', N₀ + (N₁ + N₂), B * θ ^ N₂, mul_nonneg hB (pow_nonneg hθ.le _), ?_, ?_, ?_⟩
  · intro n
    rw [hAgree, mul_assoc, ← pow_add, Nat.add_assoc N₀, Nat.add_assoc N₁]
    exact hClose (N₂ + n)
  · intro n
    rw [hAgree]
    exact hProb (N₂ + n)
  · intro n
    rw [hAgree]
    exact (hIn n).2

end RestartedCG
