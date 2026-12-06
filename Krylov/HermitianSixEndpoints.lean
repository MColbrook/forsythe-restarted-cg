module
public import Krylov.HermitianSixTracking
/-! # Endpoint alternatives along convergent pairs of dual roots

The bounded-degree root limit and uniqueness argument follow
`RestartedCG.sixNodeSpectralClusterAlternatives`. -/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
theorem six_cluster_convergence (e : Fin 6 → ℝ) (A : Finset ℝ) (K : ℕ → ℝ[X])
    (ν : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (he : StrictMono e) :
    let J := Finset.univ.image e
    let S := J∪A
    let d := A.card+2
    let left := ∃ g∈A, g∈Set.Ioo (e 0) (e 1)
    let right := ∃ g∈A, g∈Set.Ioo (e 4) (e 5)
    Disjoint J A →
    (∀ g∈A, g∈Set.Ioo (e 0) (e 1) ∨ g∈Set.Ioo (e 2) (e 3) ∨ g∈Set.Ioo (e 4) (e 5)) →
    (∀ n, 0<H n) → (∀ n, (K n).IsMonicOfDegree d) →
    (∀ n x, x∈S → 0 < ν n x) → (∀ n x, x∈S → (K n).eval x ≠ 0) →
    (∀ n (q : ℝ[X]), q.natDegree < d → (∑ x∈S, ν n x*(K n*q).eval x)=0) →
    (∀ n x, x∈S → ν (n+2) x*((K (n+1)).eval x)^2=H n/H (n+1)*(ν n x*((K n).eval x)^2)) →
    (∀ x∈J, Tendsto (fun n => (K (n+1)).eval x/(K n).eval x) atTop (𝓝 1)) →
    (∀ᶠ n in atTop, (K n).eval (e 1)*(K n).eval (e 2)<0 ∧ (K n).eval (e 3)*(K n).eval (e 4)<0) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (ρ σ : ℝ),
      let Q := Lagrange.nodal A id*(X-C ρ)*(X-C σ)
      StrictMono ψ ∧ ρ∈Set.Icc (e 1) (e 2) ∧ σ∈Set.Icc (e 3) (e 4) ∧
      (∀ j, Tendsto (fun n => (K (φ (ψ n))).coeff j) atTop (𝓝 (Q.coeff j))) ∧
      (∀ j, Tendsto (fun n => (K (φ (ψ n)+1)).coeff j) atTop (𝓝 (Q.coeff j))) ∧
      (left → ρ=e 2 ∨ σ=e 4) ∧ (right → ρ=e 1 ∨ σ=e 3)) →
    ∃ G : ℝ[X], ∀ z, Tendsto (fun n => (K n).eval z) atTop (𝓝 (G.eval z)) := by
  intro J S d left right hDis hExternal hH hmon hν hKne horth hupdate hRatio hsign hcluster
  apply six_interior_convergence e A K ν H he hDis hExternal hH hmon hν hKne horth hupdate hRatio hsign
  · intro φ hφ
    obtain ⟨ψ,a,c,hψ,ha,hc,hk,hk',_⟩ := hcluster φ hφ
    exact ⟨ψ,a,c,hψ,ha,hc,hk,hk'⟩
  intro N ρ σ hLoc hRoot u φ hφ hu
  let f := fun n => N+φ n
  have hf : StrictMono f := fun i j h => Nat.add_lt_add_left (hφ h) N
  obtain ⟨ψ,a,c,hψ,ha,hc,hK,_,hl,hr⟩ := hcluster f hf
  have h12 := he (show (1 : Fin 6) < 2 from by decide)
  have h23 := he (show (2 : Fin 6) < 3 from by decide)
  have h34 := he (show (3 : Fin 6) < 4 from by decide)
  let G := Lagrange.nodal A id * (X - Polynomial.C a) * (X - Polynomial.C c)
  have hG : G.natDegree ≤ A.card + 2 := by
    have hN : IsMonicOfDegree (Lagrange.nodal A id) A.card :=
      ⟨Lagrange.natDegree_nodal, Lagrange.nodal_monic⟩
    have hL (s : ℝ) : IsMonicOfDegree (X - Polynomial.C s) 1 :=
      ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
    exact ((hN.mul (hL a)).mul (hL c)).natDegree_eq.le
  have huR : Tendsto (fun n ↦ ρ (φ (ψ n))) atTop (𝓝 u.1) :=
    continuous_fst.continuousAt.tendsto.comp (hu.comp hψ.tendsto_atTop)
  have huS : Tendsto (fun n ↦ σ (φ (ψ n))) atTop (𝓝 u.2) :=
    continuous_snd.continuousAt.tendsto.comp (hu.comp hψ.tendsto_atTop)
  have hu₁L : u.1 ∈ Set.Icc (e 1) (e 2) :=
    isClosed_Icc.mem_of_tendsto huR (Eventually.of_forall fun n ↦ (hLoc (φ (ψ n))).1)
  have hu₂L : u.2 ∈ Set.Icc (e 3) (e 4) :=
    isClosed_Icc.mem_of_tendsto huS (Eventually.of_forall fun n ↦ (hLoc (φ (ψ n))).2)
  have hu₁ : G.IsRoot u.1 := boundedDegreeRootLimit (A.card + 2) _ G _ u.1
    (fun n ↦ (hmon _).natDegree_eq.le) hG hK huR
    (Eventually.of_forall fun n ↦ (hRoot (φ (ψ n))).1)
  have hu₂ : G.IsRoot u.2 := boundedDegreeRootLimit (A.card + 2) _ G _ u.2
    (fun n ↦ (hmon _).natDegree_eq.le) hG hK huS
    (Eventually.of_forall fun n ↦ (hRoot (φ (ψ n))).2)
  have hOutside (g : ℝ) (hg : g ∈ A) :
      g ∉ Set.Icc (e 1) (e 2) ∧ g ∉ Set.Icc (e 3) (e 4) := by
    rcases hExternal g hg with h | h | h
    · exact ⟨fun hg ↦ h.2.not_ge hg.1, fun hg ↦ (h.2.trans (h12.trans h23)).not_ge hg.1⟩
    · exact ⟨fun hg ↦ h.1.not_ge hg.2, fun hg ↦ h.2.not_ge hg.1⟩
    · exact ⟨fun hg ↦ (h23.trans (h34.trans h.1)).not_ge hg.2, fun hg ↦ h.1.not_ge hg.2⟩
  obtain ⟨hUniq₁, hUniq₂⟩ :=
    sixNodeGapLimitUniqueness A (e 1) (e 2) (e 3) (e 4) a c h23 ha hc hOutside
  have hau : u.1 = a := (hUniq₁ _ hu₁L).mp hu₁
  have hcu : u.2 = c := (hUniq₂ _ hu₂L).mp hu₂
  exact ⟨fun h => by rw [hau,hcu]; exact hl h, fun h => by rw [hau,hcu]; exact hr h⟩
end ForsytheKrylov.Hermitian
