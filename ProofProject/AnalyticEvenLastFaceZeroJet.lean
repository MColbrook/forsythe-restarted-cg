module

public import ProofProject.SmoothHadamardDivision

@[expose] public section


/-!
# Lifting a zero first jet through one even signed coordinate

If a differentiable function on `P × ℝ` is even in its last coordinate,
then its derivative in that coordinate vanishes on the zero face. Thus a
zero first jet of the restriction to that face is already a zero full first
jet. This elementary bridge is used on the one-deleted-node branches of
the fixed union.
-/

namespace ProofProject

noncomputable section

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A zero first jet on the zero slice of an exactly even last coordinate
is a zero first jet in the full product space. -/
theorem value_and_fderiv_zero_of_even_last_of_slice_zeroJet
    {f : P × ℝ → ℝ} {p : P}
    (hf : DifferentiableAt ℝ f (p, 0))
    (heven : ∀ x : P × ℝ, f (x.1, -x.2) = f x)
    (hvalue : f (p, 0) = 0)
    (hslice : fderiv ℝ (fun q : P ↦ f (q, 0)) p = 0) :
    f (p, 0) = 0 ∧ fderiv ℝ f (p, 0) = 0 := by
  let inc : P →L[ℝ] P × ℝ := ContinuousLinearMap.inl ℝ P ℝ
  have hcomp : HasFDerivAt (fun q : P ↦ f (q, 0))
      ((fderiv ℝ f (p, 0)).comp inc) p := by
    have hraw := HasFDerivAt.comp
      (f := fun q : P ↦ inc q) (g := f) p
        hf.hasFDerivAt inc.hasFDerivAt
    simpa [inc, Function.comp_def] using hraw
  have hfirst : ∀ v : P,
      (fderiv ℝ f (p, 0)) (v, 0) = 0 := by
    intro v
    have happ := congrArg
      (fun L : P →L[ℝ] ℝ ↦ L v) hcomp.fderiv
    rw [hslice] at happ
    simpa [inc] using happ.symm
  have hvertical : HasDerivAt (fun t : ℝ ↦ f (p, t))
      ((fderiv ℝ f (p, 0)) (0, 1)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ (p, t)) (0, 1) 0 := by
      have hin : HasFDerivAt
          (ContinuousLinearMap.inr ℝ P ℝ : ℝ → P × ℝ)
          (ContinuousLinearMap.inr ℝ P ℝ) (0 : ℝ) :=
        (ContinuousLinearMap.inr ℝ P ℝ).hasFDerivAt
      have hsum : HasFDerivAt
          (fun t : ℝ ↦ (p, (0 : ℝ)) + (0, t))
          (ContinuousLinearMap.inr ℝ P ℝ) 0 := by
        simpa using hin.const_add (p, (0 : ℝ))
      simpa using hsum.hasDerivAt
    simpa [Function.comp_def] using
      hf.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hinner
  have hverticalEven : (fun t : ℝ ↦ f (p, -t)) =ᶠ[nhds 0]
      (fun t : ℝ ↦ f (p, t)) :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa using heven (p, t)
  have hlast : (fderiv ℝ f (p, 0)) (0, 1) = 0 :=
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hvertical hverticalEven
  constructor
  · exact hvalue
  · apply ContinuousLinearMap.ext
    intro z
    have hsplit : z = (z.1, (0 : ℝ)) + (0, z.2) := by
      ext <;> simp
    rw [hsplit, map_add, hfirst]
    have hscale : ((0 : P), z.2) =
        z.2 • ((0 : P), (1 : ℝ)) := by
      ext <;> simp
    rw [hscale, map_smul, hlast, smul_zero, add_zero]
    rfl

/-- A zero first jet after setting the middle scalar coordinate to zero,
together with exact evenness in that coordinate, is a zero first jet in the
full reassociated product.  This is the reflected form of
`value_and_fderiv_zero_of_even_last_of_slice_zeroJet`. -/
theorem value_and_fderiv_zero_of_even_middle_of_slice_zeroJet
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : (P × ℝ) × Q → ℝ} {p : P} {q : Q}
    (hf : DifferentiableAt ℝ f ((p, 0), q))
    (heven : ∀ x : (P × ℝ) × Q,
      f ((x.1.1, -x.1.2), x.2) = f x)
    (hvalue : f ((p, 0), q) = 0)
    (hslice : fderiv ℝ (fun z : P × Q ↦ f ((z.1, 0), z.2)) (p, q) = 0) :
    f ((p, 0), q) = 0 ∧ fderiv ℝ f ((p, 0), q) = 0 := by
  let inc : P × Q →L[ℝ] (P × ℝ) × Q :=
    ((ContinuousLinearMap.fst ℝ P Q).prod
      (0 : P × Q →L[ℝ] ℝ)).prod
        (ContinuousLinearMap.snd ℝ P Q)
  have hcomp : HasFDerivAt (fun z : P × Q ↦ f ((z.1, 0), z.2))
      ((fderiv ℝ f ((p, 0), q)).comp inc) (p, q) := by
    have hraw := HasFDerivAt.comp
      (f := fun z : P × Q ↦ inc z) (g := f) (p, q)
        hf.hasFDerivAt inc.hasFDerivAt
    simpa [inc, Function.comp_def] using hraw
  have htangent : ∀ v : P × Q,
      (fderiv ℝ f ((p, 0), q)) ((v.1, 0), v.2) = 0 := by
    intro v
    have happ := congrArg
      (fun L : (P × Q) →L[ℝ] ℝ ↦ L v) hcomp.fderiv
    rw [hslice] at happ
    simpa [inc] using happ.symm
  have hvertical : HasDerivAt (fun t : ℝ ↦ f ((p, t), q))
      ((fderiv ℝ f ((p, 0), q)) ((0, 1), 0)) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ ((p, t), q))
        (((0 : P), (1 : ℝ)), (0 : Q)) 0 := by
      have hin : HasFDerivAt
          (((ContinuousLinearMap.inr ℝ P ℝ).prod
            (0 : ℝ →L[ℝ] Q)))
          (((ContinuousLinearMap.inr ℝ P ℝ).prod
            (0 : ℝ →L[ℝ] Q))) (0 : ℝ) :=
        ((ContinuousLinearMap.inr ℝ P ℝ).prod
          (0 : ℝ →L[ℝ] Q)).hasFDerivAt
      have hsum := hin.const_add ((p, (0 : ℝ)), q)
      simpa using hsum.hasDerivAt
    simpa [Function.comp_def] using
      hf.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hinner
  have hverticalEven : (fun t : ℝ ↦ f ((p, -t), q)) =ᶠ[nhds 0]
      (fun t : ℝ ↦ f ((p, t), q)) :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa using heven ((p, t), q)
  have hmiddle : (fderiv ℝ f ((p, 0), q)) ((0, 1), 0) = 0 :=
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero
      hvertical hverticalEven
  constructor
  · exact hvalue
  · apply ContinuousLinearMap.ext
    intro z
    have hsplit : z = ((z.1.1, (0 : ℝ)), z.2) +
        (((0 : P), z.1.2), (0 : Q)) := by
      ext <;> simp
    rw [hsplit, map_add, htangent (z.1.1, z.2)]
    have hscale : (((0 : P), z.1.2), (0 : Q)) =
        z.1.2 • (((0 : P), (1 : ℝ)), (0 : Q)) := by
      ext <;> simp
    rw [hscale, map_smul, hmiddle, smul_zero, add_zero]
    simp

end

end ProofProject
