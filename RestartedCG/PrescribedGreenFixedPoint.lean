module

public import RestartedCG.PrescribedGreenFixedPointStatement
public import RestartedCG.PrescribedGreenEvolution
public import RestartedCG.QuarticExampleContractions

@[expose] public section


namespace ForsytheCG

open scoped ENNReal

private theorem prescribedStartPos : 0 < prescribedStart :=
  prescribedCGScales.2.2.1

attribute [local irreducible] prescribedStart

theorem prescribedGreenFixedPoint : PrescribedGreenFixedPoint := by
  intro E _ _ _ A st cu S U nonlinear remainder N M K C_conv L_nl R_rem
    hsU hComm hsIm huIm hs₀ hu₀ hs huL huR hProd hSum hMap hLip
  obtain ⟨u₀, hu₀fix, hUnique⟩ :=
    prescribedGreenContraction E st cu nonlinear remainder hSum hMap hLip
  have hEquiv (u : RestartedCG.ShadowingSequence E) (hu : ‖u‖ ≤ 1) :
      (∀ k, u k = prescribedGreenOutput st cu nonlinear remainder u k) ↔
      (S (prescribedGreenCoordinate u 0) = 0 ∧
        ∀ k, prescribedGreenCoordinate u (k + 1) =
          A (N + k) (prescribedGreenCoordinate u k) +
            prescribedGreenForce nonlinear remainder (N + k) (prescribedGreenCoordinate u k)) := by
    let F (k : ℕ) := prescribedGreenForce nonlinear remainder (N + k)
    let x := prescribedGreenCoordinate u
    let w (k : ℕ) := Real.sqrt ((N + k : ℕ) : ℝ)
    let s (n k : ℕ) := st (N + n) (N + k)
    let c (n k : ℕ) := cu (N + n) (N + k)
    have hw (k : ℕ) : 0 < w k := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast (show 0 < N + k from prescribedStartPos.trans_le (Nat.le_add_right N k))
    have hxBound (k : ℕ) : ‖x k‖ ≤ (w k)⁻¹ := by
      have hc : ‖u k‖ ≤ 1 := (lp.norm_apply_le_norm (p := ∞) (by simp) u k).trans hu
      rw [show x k = (w k)⁻¹ • u k from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hw k).le)]
      simpa using mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr (hw k).le)
    have hSum' (n : ℕ) : Summable (fun j : ℕ ↦ c n (n + j + 1) (F (n + j) (x (n + j)))) := by
      have h := hSum u hu n
      change Summable (fun j : ℕ ↦ cu (N + n) (N + (n + j) + 1) (F (n + j) (x (n + j)))) at h
      change Summable (fun j : ℕ ↦ cu (N + n) (N + (n + j + 1)) (F (n + j) (x (n + j))))
      simpa only [Nat.add_assoc] using h
    have hEnd := prescribedGreenBoundaryDecay E N K c x prescribedStartPos hProd hxBound
    have hEv := prescribedGreenEvolution E (fun k ↦ A (N + k)) s c S U F x
      hsU hComm hsIm huIm hs₀ hu₀ hs huL huR hSum' hEnd
    let y (k : ℕ) : E :=
      (∑ i ∈ Finset.range k, s k (i + 1) (F i (x i))) -
        ∑' j : ℕ, c k (k + j + 1) (F (k + j) (x (k + j)))
    have hy (k : ℕ) : prescribedGreenOutput st cu nonlinear remainder u k = w k • y k := by
      simp only [prescribedGreenOutput, prescribedGreenBackwardTerm, w, y, s, c, F, x, N, Nat.add_assoc]
    rw [and_comm, ← hEv]
    change (∀ k, u k = prescribedGreenOutput st cu nonlinear remainder u k) ↔ ∀ k, x k = y k
    constructor
    · intro h k
      rw [show x k = (w k)⁻¹ • u k from rfl, h k, hy, smul_smul, inv_mul_cancel₀ (hw k).ne', one_smul]
    · intro h k
      rw [hy, ← h k, show x k = (w k)⁻¹ • u k from rfl, smul_smul, mul_inv_cancel₀ (hw k).ne', one_smul]
  exact ⟨u₀, ⟨hu₀fix.1, (hEquiv u₀ hu₀fix.1).1 hu₀fix.2⟩, fun u hu ↦
    hUnique u ⟨hu.1, (hEquiv u hu.1).2 hu.2⟩⟩

end ForsytheCG
