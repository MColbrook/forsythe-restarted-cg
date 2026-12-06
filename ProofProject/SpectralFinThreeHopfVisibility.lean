module

public import ProofProject.SpectralExpectedHopfSpectrum

@[expose] public section


/-!
# Visibility of a rotating pair in the three-dimensional theta block

The universal theta eigenvector has first coordinate zero and real
eigenvalue two. A nontrivial real rotating pair cannot also be contained in
that coordinate plane: the pair spans the plane, while a real eigenvector
cannot belong to its rotating invariant subspace.
-/

namespace ProofProject

noncomputable section

open Matrix

set_option maxHeartbeats 2000000

/-- A real rotating pair with nonzero angular speed is linearly independent,
even when the invariant plane has a nonzero common real growth rate. -/
theorem spectral_rotatingPair_linearIndependent
    {n : ℕ} {A : Module.End ℝ (Fin n → ℝ)}
    {sigma omega : ℝ} (homega : omega ≠ 0)
    (u v : Fin n → ℝ) (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : A u = sigma • u - omega • v)
    (hv : A v = omega • u + sigma • v) :
    LinearIndependent ℝ ![u, v] := by
  have hu0 : u ≠ 0 := by
    intro huzero
    have hvzero : v = 0 := by
      have h : omega • v = 0 := by
        have hu' := hu
        rw [huzero, map_zero, smul_zero, zero_sub] at hu'
        simpa only [neg_eq_zero] using hu'.symm
      exact (smul_eq_zero.mp h).resolve_left homega
    exact hnonzero.elim (fun h ↦ h huzero) (fun h ↦ h hvzero)
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hA := congrArg A hst
  rw [map_add, map_smul, map_smul, hu, hv, map_zero] at hA
  have hrotScaled : omega • (t • u - s • v) = 0 := by
    calc
      omega • (t • u - s • v) =
          s • (sigma • u - omega • v) +
            t • (omega • u + sigma • v) -
              sigma • (s • u + t • v) := by module
      _ = 0 := by rw [hst, hA]; simp
  have hrot : t • u - s • v = 0 :=
    (smul_eq_zero.mp hrotScaled).resolve_left homega
  have hcombo : (s ^ 2 + t ^ 2) • u = 0 := by
    calc
      (s ^ 2 + t ^ 2) • u =
          s • (s • u + t • v) + t • (t • u - s • v) := by module
      _ = 0 := by rw [hst, hrot]; simp
  have hsq : s ^ 2 + t ^ 2 = 0 :=
    (smul_eq_zero.mp hcombo).resolve_right hu0
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

/-- In dimension three, a rotating pair and a nonzero real eigenvector in
the coordinate plane `x 0 = 0` force the pair to be visible in coordinate
zero.  No characteristic-polynomial assumption is needed. -/
theorem finThree_rotatingPair_visible_of_realEigenvector
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (sigma omega lambda : ℝ) (homega : 0 < omega)
    (u v w : Fin 3 → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : M.mulVec u = sigma • u - omega • v)
    (hv : M.mulVec v = omega • u + sigma • v)
    (hw : M.mulVec w = lambda • w)
    (hwne : w ≠ 0) (hwzero : w 0 = 0) :
    u 0 ≠ 0 ∨ v 0 ≠ 0 := by
  by_contra hvisible
  push_neg at hvisible
  let A : Module.End ℝ (Fin 3 → ℝ) := M.toLin'
  have huA : A u = sigma • u - omega • v := by
    simpa only [A, Matrix.toLin'_apply] using hu
  have hvA : A v = omega • u + sigma • v := by
    simpa only [A, Matrix.toLin'_apply] using hv
  have hlin : LinearIndependent ℝ ![u, v] :=
    spectral_rotatingPair_linearIndependent homega.ne'
      u v hnonzero huA hvA
  let phi : Module.Dual ℝ (Fin 3 → ℝ) :=
    LinearMap.proj (0 : Fin 3)
  let plane : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker phi
  have hphi : phi ≠ 0 := by
    intro h
    have happly := LinearMap.congr_fun h (Pi.single (0 : Fin 3) 1)
    simpa [phi] using happly
  have hfinplane : Module.finrank ℝ plane = 2 := by
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hphi
    change Module.finrank ℝ plane + 1 =
      Module.finrank ℝ (Fin 3 → ℝ) at hker
    rw [Module.finrank_fin_fun] at hker
    norm_num at hker
    omega
  have hfinspan : Module.finrank ℝ
      (Submodule.span ℝ ({u, v} : Set (Fin 3 → ℝ))) = 2 := by
    rw [← Matrix.range_cons_cons_empty u v ![]]
    simpa using finrank_span_eq_card hlin
  have hspanle :
      Submodule.span ℝ ({u, v} : Set (Fin 3 → ℝ)) ≤ plane := by
    apply Submodule.span_le.2
    intro x hx
    have hxuv : x = u ∨ x = v := by simpa using hx
    rcases hxuv with hxu | hxv
    · rw [hxu]
      change phi u = 0
      simpa [phi] using hvisible.1
    · rw [hxv]
      change phi v = 0
      simpa [phi] using hvisible.2
  have hplaneEq : plane =
      Submodule.span ℝ ({u, v} : Set (Fin 3 → ℝ)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_le hspanle
    rw [hfinplane, hfinspan]
  have hwPlane : w ∈ plane := by
    change phi w = 0
    simpa [phi] using hwzero
  have hwSpan : w ∈
      Submodule.span ℝ ({u, v} : Set (Fin 3 → ℝ)) := by
    rw [← hplaneEq]
    exact hwPlane
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hwSpan
  have hM := congrArg (fun x ↦ M.mulVec x) hst
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul] at hM
  rw [hu, hv, hw] at hM
  have hcomb :
      (s * (sigma - lambda) + t * omega) • u +
        (-s * omega + t * (sigma - lambda)) • v = 0 := by
    calc
      _ = s • (sigma • u - omega • v) +
            t • (omega • u + sigma • v) -
              lambda • (s • u + t • v) := by module
      _ = 0 := by rw [hst, hM]; simp
  have hcoeff := (LinearIndependent.pair_iff.mp hlin)
    (s * (sigma - lambda) + t * omega)
    (-s * omega + t * (sigma - lambda)) hcomb
  have hsScaled :
      ((sigma - lambda) ^ 2 + omega ^ 2) * s = 0 := by
    linear_combination (sigma - lambda) * hcoeff.1 - omega * hcoeff.2
  have hdet : (sigma - lambda) ^ 2 + omega ^ 2 ≠ 0 := by
    positivity
  have hs : s = 0 := (mul_eq_zero.mp hsScaled).resolve_left hdet
  have htScaled :
      ((sigma - lambda) ^ 2 + omega ^ 2) * t = 0 := by
    linear_combination omega * hcoeff.1 + (sigma - lambda) * hcoeff.2
  have ht : t = 0 := (mul_eq_zero.mp htScaled).resolve_left hdet
  apply hwne
  rw [← hst, hs, ht]
  simp

/-- The universal theta eigenvector is nonzero and belongs to the
first-coordinate-zero plane, so any nontrivial rotating theta pair is
visible there. -/
theorem finThree_rotatingPair_visible_of_universalTheta
    (M : Matrix (Fin 3) (Fin 3) ℝ)
    (sigma omega : ℝ) (homega : 0 < omega)
    (u v : Fin 3 → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : M.mulVec u = sigma • u - omega • v)
    (hv : M.mulVec v = omega • u + sigma • v)
    (huniversal : M.mulVec spectralCriticalUniversalThetaVector =
      (2 : ℝ) • spectralCriticalUniversalThetaVector) :
    u 0 ≠ 0 ∨ v 0 ≠ 0 := by
  apply finThree_rotatingPair_visible_of_realEigenvector
    M sigma omega 2 homega u v spectralCriticalUniversalThetaVector
      hnonzero hu hv huniversal
  · intro h
    have h1 := congrFun h (1 : Fin 3)
    simpa [spectralCriticalUniversalThetaVector] using h1
  · simp [spectralCriticalUniversalThetaVector]

end

end ProofProject
