module
public import Krylov.HermitianLog
public import Krylov.HermitianDual
public import RestartedCG.CompactSequenceClusterSet
public import RestartedCG.GeometricOmittedWeightMass
public import ProofProject.RestartFourFixedSheetReturn
public import ProofProject.GeneralSquaredWeightFirstJet

/-! # Restriction of Hermitian residual weights to the persistent nodes

The compactness and geometric estimates in `retained_mass` follow
`RestartedCG.canonicalPersistentSupportBounds`. The actual multiplier here
comes from the residual polynomial normalised at the origin.
-/
@[expose] public section
noncomputable section
open Filter Set Polynomial ProofProject
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem retained_mass {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p) {Q : ℝ[X]} {h : ℝ}
    (hh : 0 < h) (hQ0 : Q.eval 0 = 1) (hdeg : Q.natDegree ≤ 2*s)
    (hH : Tendsto (fun n => energy x (weights y n) (p n)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => ((p k)*(p (k+1))).coeff j) atTop (𝓝 (Q.coeff j))) :
    let S := Finset.univ.filter (fun i => (∀ n, 0 < weights y n i) ∧ Q.eval (x i)^2=h^2)
    (∀ i ∈ S, Tendsto (fun n => weights y (2*(n+1)) i / weights y (2*n) i) atTop (𝓝 1)) ∧
    (∃ (N : ℕ) (C θ : ℝ), 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n, 0 ≤ 1-(∑ i ∈ S, weights y (2*(N+n)) i) ∧
        1-(∑ i ∈ S, weights y (2*(N+n)) i) ≤ C * θ ^ n) ∧
    (∀ u (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun n => weights y (2*φ n)) atTop (𝓝 u) →
      ∀ i, 0 < u i → i ∈ S) := by
  classical
  intro S
  let w := weights y
  let ev (n : ℕ) := w (2*n)
  let H := fun k => energy x (w k) (p k)
  let q := fun i => Q.eval (x i)
  let a (n : ℕ) (i : ι) := ((p (2*n)*p (2*n+1)).eval (x i))^2 / (H (2*n)*H (2*n+1))
  let α := fun i => q i ^ 2/(h*h)
  have hw k i : 0 ≤ w k i := sq_nonneg _
  have hs k : ∑ i, w k i = 1 := r.unit k
  have hUpd n i : ev (n+1) i=ev n i * a n i := by
    dsimp only [ev,w,a,H]
    rw [show 2*(n+1) = (2*n+1)+1 by omega,r.weight_step,r.weight_step (2*n),eval_mul]; ring
  have hk : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun _ => by omega)).tendsto_atTop
  have hk' : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun _ => by omega)).tendsto_atTop
  have hLim i : Tendsto (fun n => a n i) atTop (𝓝 (α i)) := by
    have hd k : (p k * p (k+1)).natDegree ≤ 2*s := natDegree_mul_le.trans
      ((Nat.add_le_add (r.minimum k).1.2 (r.minimum _).1.2).trans_eq (by omega))
    have hE : Tendsto (fun k => (p k*p (k+1)).eval (x i)) atTop (𝓝 (Q.eval (x i))) := by
      simp_rw [(p _ * p _).eval_eq_sum_range' (Nat.lt_succ_of_le (hd _)) (x i),
        Q.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (x i)]
      exact tendsto_finsetSum _ fun j _ => (hQ j).mul_const _
    exact ((hE.comp hk).pow 2).div ((hH.comp hk).mul (hH.comp hk')) (mul_ne_zero hh.ne' hh.ne')
  have hLevel (u : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ) (hlim : Tendsto (ev ∘ φ) atTop (𝓝 u))
      (i : ι) (hi : 0 < u i) : q i = h :=
    (support_of_limits hx0 hw hs r.minimum r.positive r.weight_step hQ0 hdeg hH hQ u _
      (hk.comp hφ.tendsto_atTop) hlim).1 _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp,hi⟩,rfl⟩)
  have hPos n i (hi : i ∈ S) : 0 < w (2*n) i := (Finset.mem_filter.mp hi).2.1 (2*n)
  have hRet i (hi : i ∈ S) : q i^2=h^2 := (Finset.mem_filter.mp hi).2.2
  have hOmit i (hi : i ∉ S) : (∀ᶠ n in atTop, ev n i = 0) ∨ ((∀ n, 0 < ev n i) ∧ q i^2 ≠ h^2) := by
    by_cases hp : ∀ n, 0 < w n i
    · exact Or.inr ⟨fun n => hp _,fun h => hi (Finset.mem_filter.mpr ⟨by simp,hp,h⟩)⟩
    push_neg at hp
    obtain ⟨k,hk₀⟩ := hp
    have hzero (n : ℕ) : w (k+n) i = 0 := by
      induction n with
      | zero => simpa using le_antisymm hk₀ (hw k i)
      | succ n ih =>
        change weights y (k+(n+1)) i = 0
        rw [show k+(n+1)=(k+n)+1 by omega,r.weight_step,show weights y (k+n) i=0 from ih]; simp
    exact Or.inl ((hk.eventually_ge_atTop k).mono fun n hn => by
      simpa only [Nat.add_sub_of_le hn,ev] using hzero (2*n-k))
  let K := {u | MapClusterPt u atTop ev}
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hev (n : ℕ) : ev n ∈ B := by
    intro i _
    have hb := Finset.single_le_sum (fun j _ ↦ hw (2 * n) j) (Finset.mem_univ i)
    exact ⟨hw (2 * n) i, hb.trans_eq (hs (2 * n))⟩
  obtain ⟨_, _, hKB, _, hSub, hConst⟩ := RestartedCG.compactSequenceClusterSet _ ev B hB hev
  have hSupport (u) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hLim' : Tendsto (ev ∘ φ) atTop (𝓝 u)) (i : ι) (hi : 0 < u i) : i ∈ S := by
    by_contra hout
    rcases hOmit i hout with hz | ⟨_, hne⟩
    · have h0 : ∀ᶠ n in atTop, ev (φ n) i = 0 := hφ.tendsto_atTop.eventually hz
      have hcoord : Tendsto (fun n ↦ ev (φ n) i) atTop (𝓝 (u i)) :=
        tendsto_pi_nhds.mp hLim' i
      have hzero : Tendsto (fun n ↦ ev (φ n) i) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        exact h0.mono (fun _ hz ↦ hz.symm)
      exact hi.ne' (tendsto_nhds_unique hcoord hzero)
    · exact hne (by rw [hLevel u φ hφ hLim' i hi])
  have hOmitData (i : ι) (hi : i ∉ S) :
      (∀ᶠ n in atTop, ev n i = 0) ∨
        ((∀ n, 0 < ev n i) ∧ Tendsto (fun n ↦ ev n i) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ a n i) atTop (𝓝 (α i)) ∧ α i ≠ 1) := by
    rcases hOmit i hi with hz | ⟨hp, hn⟩
    · exact Or.inl hz
    · refine Or.inr ⟨hp, ?_, hLim i, ?_⟩
      · apply hConst (fun u ↦ u i) 0 (continuous_apply i)
        intro u hu
        obtain ⟨φ, hφ, hφu⟩ := (hSub u).1 hu
        have hNonneg : 0 ≤ u i := (hKB hu i (Set.mem_univ _)).1
        exact le_antisymm (not_lt.mp (fun hp' ↦ hi (hSupport u φ hφ hφu i hp'))) hNonneg
      · intro heq
        have ha : q i ^ 2 = h * h :=
          (div_eq_iff (mul_ne_zero hh.ne' hh.ne')).1 heq |>.trans (one_mul _)
        exact hn (by simpa only [pow_two] using ha)
  refine ⟨?_, RestartedCG.geometricOmittedWeightMass S ev a α (fun n i ↦ hw _ i) (fun n ↦ hs _) hUpd hOmitData,
    hSupport⟩
  intro i hi
  have hRatio (n : ℕ) : w (2 * (n + 1)) i / w (2 * n) i = a n i := by
    change ev (n+1) i / ev n i = a n i
    rw [hUpd n i, mul_comm, mul_div_cancel_right₀ _ (hPos n i hi).ne']
  rw [show (fun n ↦ w (2 * (n + 1)) i / w (2 * n) i) = fun n ↦ a n i from funext hRatio]
  have hα : α i = 1 := by
    change q i ^ 2 / (h * h) = 1
    rw [hRet i hi, pow_two, div_self (mul_ne_zero hh.ne' hh.ne')]
  rw [← hα]
  exact hLim i

end ForsytheKrylov.Hermitian
