module
public import Krylov.NormalOrbitContract
public import Krylov.NormalMatrixResult
public import Krylov.MatrixCycles
/-! # GMRES on the affine Krylov space at the least possible order -/
@[expose] public section
noncomputable section
open Filter Topology Polynomial Matrix Set
open scoped BigOperators
namespace ForsytheKrylov.NormalOrbit
open NormalOrbitContract
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine_action {s : ℕ} (A : Matrix ι ι ℂ) (b x : ι → ℂ) (c : Fin s → ℂ) :
    residual A b (affine A b x c)=(aeval A (MatrixCycles.poly c))*ᵥ(residual A b x) := by
  let r := residual A b x
  have hpoly : aeval A (MatrixCycles.poly c)=1-∑ j,c j • A^((j:ℕ)+1) := by simp [MatrixCycles.poly,Algebra.algebraMap_eq_smul_one]
  rw [hpoly,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.sum_mulVec]
  have hstep (j : Fin s) : A*ᵥ(c j • ((A^(j:ℕ))*ᵥr))=(c j • A^((j:ℕ)+1))*ᵥr := by
    rw [Matrix.mulVec_smul,Matrix.smul_mulVec,Matrix.mulVec_mulVec,pow_succ']
  change b-A*ᵥ(x+∑ j,c j • ((A^(j:ℕ))*ᵥr))=r-_
  rw [Matrix.mulVec_add,Matrix.mulVec_sum,sub_add_eq_sub_sub]
  exact congrArg (fun z => r-z) (Finset.sum_congr rfl fun j _ => hstep j)

private theorem degree_lt {s : ℕ} {q : ℂ[X]} : q.degree < (s+1:ℕ) ↔ q.natDegree ≤ s := by
  by_cases hq : q=0
  · simp [hq]
  · rw [Polynomial.degree_eq_natDegree hq]; exact_mod_cast Nat.lt_succ_iff

theorem leastAffineOrder : LeastAffineOrder := by
  constructor
  · intro I _ _ A s b x hA hs hr
    have hn : A.charpoly.eval 0≠0 := by
      intro h
      apply hA
      rw [Matrix.det_eq_sign_charpoly_coeff,coeff_zero_eq_eval_zero,h,mul_zero]
    let q := C (A.charpoly.eval 0)⁻¹*A.charpoly
    have hq0 : q.eval 0=1 := by simp [q,hn]
    have hd : q.natDegree≤ s := (natDegree_C_mul_le _ _).trans ((Matrix.charpoly_natDegree_eq_dim A).le.trans hs)
    obtain ⟨c,hc⟩ := MatrixCycles.represent q hq0 hd
    have h := (hr 0).2 c
    rw [affine_action,hc] at h
    simp only [q,map_mul,Matrix.aeval_self_charpoly,mul_zero,Matrix.zero_mulVec,mass,Pi.zero_apply,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero] at h
    funext i
    have hi := Finset.single_le_sum (f:=fun i => ‖residual A b (x 1) i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hz : ‖residual A b (x 1) i‖=0 := by nlinarith [norm_nonneg (residual A b (x 1) i)]
    exact norm_eq_zero.mp hz
  · intro s hs
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    let I := NormalMatrix.Ix m
    let A := NormalMatrix.realMatrix m
    let hcI := NormalMatrix.matrix_order m
    refine ⟨I,inferInstance,inferInstance,A,hcI,NormalMatrix.realMatrix_normal m,NormalMatrix.realMatrix_nonsingular m,?_,?_⟩
    · let v : I → ℝ := Sum.elim (fun j : Fin 2 => if j=0 then 1 else 0) (fun _ => 1)
      refine ⟨v,?_⟩
      have hv : NormalMatrix.FullGrade (fun i => (v i : ℂ)) := (NormalMatrix.fullGrade_iff _).mpr (by
        rintro (a|j)
        · cases a <;> simp [v,NormalMatrix.encode,NormalMatrix.scale_ne]
        · simp [v,NormalMatrix.encode])
      simpa only [NormalMatrix.FullGrade,NormalMatrix.matrix,hcI,A] using hv
    intro b x₀ B v hgrade
    have hg : NormalMatrix.FullGrade v := by simpa only [NormalMatrix.FullGrade,NormalMatrix.matrix,hcI,A,B] using hgrade
    obtain ⟨r,p,hr,hp⟩ := NormalMatrix.exists_matrixRun v hg
    have hpoly := hp
    unfold NormalMatrix.IsMatrixRun at hpoly
    rw [hcI] at hpoly
    choose c hc using fun k => MatrixCycles.represent (p k) (hpoly k).2.1 (degree_lt.mp (hpoly k).1)
    let xs : ℕ → I → ℂ := Nat.rec x₀ (fun k x => affine B b x (c k))
    have hxs : ∀ k,residual B b (xs k)=r k := by
      intro k; induction k with
      | zero => exact hr.symm
      | succ k ih =>
        change residual B b (affine B b (xs k) (c k))=r (k+1)
        rw [affine_action,hc,ih,(hpoly k).2.2.2]; rfl
    refine ⟨⟨xs,rfl,fun k => ⟨⟨c k,rfl⟩,fun a => ?_⟩⟩,?_⟩
    · rw [hxs (k+1),affine_action,hxs k,(hpoly k).2.2.2]
      exact (hpoly k).2.2.1 (MatrixCycles.poly a) (degree_lt.mpr (MatrixCycles.poly_degree _)) (MatrixCycles.poly_origin _)
    · intro x hx hxrun
      let u := fun k => residual B b (x k)
      choose c hc using fun k => (hxrun k).1
      have hstep k : u (k+1)=(aeval B (MatrixCycles.poly (c k)))*ᵥ(u k) := by
        dsimp [u]; rw [hc k,affine_action]
      have hrun : NormalMatrix.IsMatrixRun u (fun k => MatrixCycles.poly (c k)) := by
        intro k
        rw [hcI]
        refine ⟨degree_lt.mpr (MatrixCycles.poly_degree _),MatrixCycles.poly_origin _,fun q hq hq0 => ?_,hstep k⟩
        obtain ⟨a,rfl⟩ := MatrixCycles.represent q hq0 (degree_lt.mp hq)
        change mass ((aeval B (MatrixCycles.poly (c k)))*ᵥ(u k)) ≤ mass ((aeval B (MatrixCycles.poly a))*ᵥ(u k))
        simpa only [u,←affine_action,←hc] using (hxrun k).2 a
      have hu0 : u 0=v := by simp only [u,hx]; rfl
      have hgu : NormalMatrix.FullGrade (u 0) := hu0 ▸ hg
      refine ⟨fun k => ⟨?_,NormalMatrix.matrix_strict_ratio u _ hrun hgu k⟩,?_⟩
      · have ha := Normal.all_active _ (NormalFamily.nodes_injective m) (NormalFamily.nodes_nonzero m)
          (fun k => NormalMatrix.encode (u k)) _ ((NormalMatrix.matrixRun_iff u _).mp hrun)
          ((NormalMatrix.fullGrade_iff _).mp hgu) k
        change 0 < Normal.mass (u k)
        rw [←NormalMatrix.mass_encode]
        exact Finset.sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (ha i)) _) Finset.univ_nonempty
      · simpa only [NormalOrbitContract.unit,mass,NormalMatrix.normalized,Normal.mass,Complex.ofReal_inv] using NormalMatrix.matrix_circle u _ hrun hgu

end ForsytheKrylov.NormalOrbit
