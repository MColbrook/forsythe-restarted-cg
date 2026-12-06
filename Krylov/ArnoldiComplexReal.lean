module
public import Krylov.ArnoldiCompress
public import Krylov.SpectralReal
/-! Real monic polynomials and signed coordinates on each initially
active complex eigenspace of a Hermitian matrix. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.ArnoldiComplex
open SpectralReal

theorem coeffRe_monic {s : ℕ} {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree=s) :
    (NormalReal.coeffRe p).Monic ∧ (NormalReal.coeffRe p).natDegree=s := by
  have bound : (NormalReal.coeffRe p).natDegree ≤ s :=
    natDegree_le_of_degree_le ((NormalReal.coeffRe_degree p).trans
      (by rw [degree_eq_natDegree hm.ne_zero,hd]))
  have leading : (NormalReal.coeffRe p).coeff s=1 := by
    rw [←hd,NormalReal.coeffRe_coeff,coeff_natDegree,hm,Complex.one_re]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ bound leading,
    natDegree_eq_of_le_of_coeff_ne_zero bound (leading ▸ one_ne_zero)⟩

variable {ι : Type*} [Fintype ι]
theorem real_min {s : ℕ} (x w : ι → ℝ) (hw : ∀ i,0≤w i) (p : ℂ[X])
    (hm : p.Monic) (hd : p.natDegree=s)
    (min : ∀ q : ℂ[X],q.Monic → q.natDegree=s → cmass x w p≤cmass x w q) :
    Arnoldi.monicMinimum s x w (NormalReal.coeffRe p) ∧
    (∀ i, w i≠0 → (p.eval (x i : ℂ)).im=0) ∧ cmass x w p=Hermitian.energy x w (NormalReal.coeffRe p) := by
  have q := coeffRe_monic hm hd
  have bound (g : ℝ[X]) (gm : g.Monic) (gd : g.natDegree=s) : cmass x w p≤Hermitian.energy x w g := by
    rw [←mass_cast]; exact min _ (gm.map _) ((gm.natDegree_map _).trans gd)
  let e i := w i*((p.eval (x i : ℂ)).im)^2
  have en i : 0≤e i := mul_nonneg (hw i) (sq_nonneg _)
  have es : ∑ i,e i=0 := le_antisymm (by
    have b := bound _ q.1 q.2
    rw [mass_split] at b
    exact nonpos_of_add_le_right b) (Finset.sum_nonneg fun i _ ↦ en i)
  have id : cmass x w p=Hermitian.energy x w (NormalReal.coeffRe p) := by rw [mass_split,es,add_zero]
  refine ⟨⟨q.1,q.2,fun g gm gd ↦ id ▸ bound g gm gd⟩,fun i hi ↦ ?_,id⟩
  have v := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ en i)).mp es i (Finset.mem_univ i)
  exact pow_eq_zero_iff (by decide : 2≠0) |>.mp ((mul_eq_zero.mp v).resolve_left hi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem coordinates {s : ℕ} (x : ι → ℝ) (u : ℕ → ι → E) (p : ℕ → ℂ[X]) (D : ℕ → ℝ)
    (active : ∀ i,u 0 i≠0) (mass : ∀ k,∑ i, ‖u k i‖^2=1) (hD : ∀ k,0<D k)
    (opt : ∀ k,(p k).Monic ∧ (p k).natDegree=s ∧ ∀ g : ℂ[X],g.Monic → g.natDegree=s →
      cmass x (fun i ↦ ‖u k i‖^2) (p k) ≤ cmass x (fun i ↦ ‖u k i‖^2) g)
    (norm : ∀ k,cmass x (fun i ↦ ‖u k i‖^2) (p k)=(D k)^2)
    (step : ∀ k i,u (k+1) i = (((D k)⁻¹:ℝ):ℂ) • ((p k).eval (x i : ℂ) • u k i)) :
    ∃ (y : ℕ → ι → ℝ) (q : ℕ → ℝ[X]) (v : ι → E), Arnoldi.MonicRun s x y q ∧
      ∀ k i,u k i=(y k i : ℂ) • v i := by
  let q k := NormalReal.coeffRe (p k)
  let v i := ((‖u 0 i‖⁻¹ : ℝ) : ℂ) • u 0 i
  let y : ℕ → ι → ℝ := Nat.rec (motive:=fun _ ↦ ι → ℝ) (fun i ↦ ‖u 0 i‖)
    (fun k prev i ↦ (q k).eval (x i)*prev i/(D k))
  have real k := real_min x (fun i ↦ ‖u k i‖^2) (fun i ↦ sq_nonneg _) (p k)
    (opt k).1 (opt k).2.1 (opt k).2.2
  have recover (k i) : u k i=(y k i : ℂ) • v i := by
    induction k with
    | zero => simp [v,y,smul_smul,norm_ne_zero_iff.mpr (active i)]
    | succ k ih =>
      rw [step]
      change _ = (↑((q k).eval (x i)*y k i/D k) : ℂ) • v i
      rw [div_eq_inv_mul,Complex.ofReal_mul,mul_smul,Complex.ofReal_mul,mul_smul,←ih]
      by_cases hz : u k i=0
      · simp [hz]
      congr 2
      apply Complex.ext
      · simp [q,eval_re]
      · simpa using (real k).2.1 i (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have vn i : ‖v i‖=1 := by simp [v,norm_smul,norm_ne_zero_iff.mpr (active i)]
  have sq k i : ‖u k i‖^2=y k i^2 := by
    rw [recover,norm_smul,vn,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have weight (k) : (fun i ↦ ‖u k i‖^2)=fun i ↦ y k i^2 := funext (sq k)
  have ec k : Hermitian.energy x (fun i ↦ y k i^2) (q k)=(D k)^2 := by
    rw [←weight,←(real k).2.2,norm]
  refine ⟨y,q,v,⟨fun k ↦ ?_,fun k ↦ ?_,fun k ↦ ?_,fun k i ↦ ?_⟩,recover⟩
  · simpa only [sq] using mass k
  · rw [←weight]; exact (real k).1
  · rw [ec]; exact pow_pos (hD _) _
  · rw [ec,Real.sqrt_sq (hD k).le]

end ForsytheKrylov.ArnoldiComplex
