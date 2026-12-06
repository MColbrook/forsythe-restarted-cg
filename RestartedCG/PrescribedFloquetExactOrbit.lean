module

public import RestartedCG.PrescribedFloquetExactOrbitStatement
public import RestartedCG.PrescribedFloquetShadowing
public import RestartedCG.PrescribedFloquetOrbitTransfer

@[expose] public section


namespace ForsytheCG

attribute [local irreducible] prescribedStart

theorem prescribedFloquetExactOrbit : PrescribedFloquetExactOrbit := by
  intro E I _ _ _ _ F γ P Q B S U NL RM weight K N δ L R w t reconstruct error admissible
    hBS hBU hSplit hS hSU hB hStable hBackward hValue hLip hK hP hStep hPos
  let nonlinear (n : ℕ) := NL (n - N)
  let remainder (n : ℕ) := RM (n - N)
  let A (k : ℕ) : E →L[ℝ] E := 1 + t k • B
  let f (k : ℕ) := prescribedGreenForce nonlinear remainder (N + k)
  have hForce (k : ℕ) (x : E) : f k x = t k • NL k x + (t k)^2 • RM k x := by
    simp only [f, t, prescribedGreenForce, nonlinear, remainder, Nat.add_sub_cancel_left, inv_pow]
  refine prescribedFloquetOrbitTransfer E I F γ P Q S A f weight K hK hP ?_ hPos ?_
  · intro k x hx
    rw [hStep k x hx, hForce, ← add_assoc]
  · exact prescribedFloquetShadowing E B S U nonlinear remainder hBS hBU hSplit hS hSU hB hStable hBackward
      (fun n x _ hx ↦ hValue (n - N) x hx) (fun n x y _ hx hy ↦ hLip (n - N) x y hx hy)

end ForsytheCG
