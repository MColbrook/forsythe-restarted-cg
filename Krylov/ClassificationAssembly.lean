module
public import Krylov.RealSystems

/-! Dimension, active grade and the two objectives in the classification. -/
@[expose] public section
noncomputable section
open Filter Polynomial Matrix
open scoped BigOperators Topology
namespace ForsytheKrylov.ClassificationAssembly
open ClassificationTarget

theorem grade_le_dimension {n : ℕ} (A : CMat n) (r : CVec n) : gradeLE A r n := by
  classical
  refine ⟨A.charpoly.roots.toFinset,?_,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
  · rintro t ⟨v,heig,hinner⟩
    have hv : v ≠ 0 := by intro h; apply hinner; simp [h]
    have ht : Module.End.HasEigenvalue A.toLin' t :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig,hv⟩
    rw [Multiset.mem_toFinset,Polynomial.mem_roots A.charpoly_monic.ne_zero]
    simpa using (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp ht

theorem grade_mono {n a b : ℕ} {A : CMat n} {r : CVec n} (h : gradeLE A r a) (hab : a ≤ b) :
    gradeLE A r b := by
  obtain ⟨S,hS,ht⟩ := h
  exact ⟨S,hS.trans hab,ht⟩

def RealGood (n _s : ℕ) (A : HermitianContract.Mat n) (b : HermitianContract.Vec n)
    (x : ℕ → HermitianContract.Vec n) :=
  (∃ k, HermitianContract.res A b (x k) = 0) ∨
    ∀ j : Fin 2, ∃ y, HermitianContract.convergence (fun k => HermitianContract.directions A b x (2*k+j.val)) y

/-- A failure at either parity of a CG orbit gives an even failure for
minimum residual on the same matrix, by restarting at that parity. -/
theorem both_objectives {n s : ℕ} (A : HermitianContract.Mat n) (hA : A.PosDef)
    (hgood : ∀ (b x₀ : HermitianContract.Vec n) (x : ℕ → HermitianContract.Vec n),
      HermitianContract.run s A b x₀ x (fun v => HermitianContract.length (HermitianContract.res A b v)) →
      RealGood n s A b x)
    (euclidean : Bool) (b x₀ : HermitianContract.Vec n) (x : ℕ → HermitianContract.Vec n)
    (hr : HermitianContract.run s A b x₀ x (if euclidean then
      (fun v => HermitianContract.length (HermitianContract.res A b v)) else HermitianContract.errorLength A b)) :
    RealGood n s A b x := by
  classical
  cases euclidean
  · by_cases hz : ∃ k, HermitianContract.res A b (x k) = 0
    · exact Or.inl hz
    refine Or.inr fun j => ?_
    by_contra fail
    let u := fun k : ℕ => x (k+j.val)
    have hcg : ProofProject.IsRestartedCGTrajectory s A b x₀ x := hr
    have hu : ProofProject.IsRestartedCGTrajectory s A b (x j.val) u := by
      refine ⟨by simp [u],fun k hk => ?_⟩
      simpa only [u,show k+1+j.val=k+j.val+1 by omega] using hcg.2 (k+j.val) hk
    have hnever : ProofProject.NeverTerminates A b u := fun k => not_exists.mp hz _
    have hfail : ¬ ∃ y, ProofProject.ConvergesInEuclideanNorm
        (fun k => ProofProject.normalizedResidual A b (u (2*k))) y := fail
    obtain ⟨b',x',z,hz',inf,div⟩ := Hermitian.mr_witness_of_cg hA s b (x j.val) u hu hnever hfail
    rcases hgood b' x' z hz' with ⟨k,hk⟩ | hc
    · exact inf k hk
    · exact div (hc 0)
  · exact hgood b x₀ x hr

theorem positive_of_grade (hgrade : GradeBound) : PositiveClassification := by
  classical
  intro s n hs euclidean traj
  have good_all (outside : ¬(4 ≤ s ∧ s+4 ≤ n)) (A : HermitianContract.Mat n)
      (b x₀ : HermitianContract.Vec n) (x : ℕ → HermitianContract.Vec n)
      (hA : A.PosDef) (hr : traj A b x₀ x) : RealGood n s A b x := by
    by_cases hn : n=0
    · subst n; exact Or.inl ⟨0,Subsingleton.elim _ _⟩
    by_cases hsmall : s=2 ∨ s=3
    · rcases Hermitian.smallPositive s n hsmall (by omega) A hA euclidean b x₀ x hr with hz | ⟨_,e,o,_,_,he,ho⟩
      · exact Or.inl hz
      · refine Or.inr fun j => ?_
        fin_cases j
        · exact ⟨e,he⟩
        · exact ⟨o,ho⟩
    · apply both_objectives A hA _ euclidean b x₀ x hr
      intro b' x' z hz
      apply RealSystems.pull_good
      have hrun := RealSystems.run A b' x' z hz
      by_cases h1 : s=1
      · subst s; exact MatrixReduction.oneStep _ _ _ (RealSystems.hermitian A hA) (RealSystems.unit A hA) hrun
      · apply hgrade _ _ _ _ _ (by omega) (RealSystems.hermitian A hA) (RealSystems.unit A hA) _ hrun
        exact grade_mono (grade_le_dimension _ _) (by omega)
  refine ⟨⟨?_,?_⟩,good_all⟩
  · rintro ⟨A,b,x₀,x,hA,hr,hinf,hbad⟩
    by_contra hout
    rcases good_all hout A b x₀ x hA hr with ⟨k,hk⟩ | h
    · exact hinf k hk
    · exact hbad (h 0)
  · rintro ⟨hs4,hn⟩
    obtain ⟨A,_,hA,h⟩ := Hermitian.positiveWitness s n hs4 hn
    obtain ⟨b,x₀,x,hx,hnon,hbad⟩ := h euclidean
    exact ⟨A,b,x₀,x,hA,hx,hnon,hbad⟩

theorem hermitian_of_components (hgrade : GradeBound)
    (hsmall : ∀ (n s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
      (s=2 ∨ s=3) → A.IsHermitian → IsUnit A.det → mrRun s A b x → good (fun k => residual A b (x k)))
    (hex : ∀ n s, 4 ≤ s → s+4 ≤ n → MixedWitness s n) : HermitianClassification := by
  classical
  intro n s hs
  have hall (outside : ¬(4 ≤ s ∧ s+4 ≤ n)) (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
      (hA : A.IsHermitian) (hunit : IsUnit A.det) (hr : mrRun s A b x) :
      good (fun k => residual A b (x k)) := by
    by_cases h1 : s = 1
    · subst s; exact MatrixReduction.oneStep A b x hA hunit hr
    by_cases hl : s=2 ∨ s=3
    · exact hsmall n s A b x hl hA hunit hr
    · exact hgrade n s A b x (by omega) hA hunit (grade_mono (grade_le_dimension _ _) (by omega)) hr
  refine ⟨⟨?_,?_⟩,hall,fun h => hex n s h.1 h.2⟩
  · rintro ⟨A,b,x,hA,hunit,hr,hinf,hbad⟩
    by_contra hout
    rcases hall hout A b x hA hunit hr with ⟨k,hk⟩ | h
    · exact hinf k hk
    · exact hbad (h 0)
  · rintro ⟨hs',hn⟩
    obtain ⟨t,b,x,ht,_,_,hr,hbad,_,_⟩ := hex n s hs' hn
    refine ⟨diagonal (fun i => (t i : ℂ)),b,x,?_,?_,hr,hbad⟩
    · rw [Matrix.IsHermitian]
      simp
    · rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.ofReal_ne_zero.mpr (ht i))

end ForsytheKrylov.ClassificationAssembly
