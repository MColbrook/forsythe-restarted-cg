module
public import Krylov.ArnoldiSpectral
public import ProofProject.SpectralCompression

/-! # Reduction to one signed coefficient per initially active eigenspace -/
@[expose] public section
noncomputable section
open Polynomial Filter ProofProject
open scoped BigOperators Topology
namespace ForsytheKrylov.Arnoldi
open Hermitian (energy)
variable {ι : Type*} [Fintype ι]

theorem MonicRun.reindex {κ : Type*} [Fintype κ] {s : ℕ} {x : ι → ℝ}
    {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]} (r : MonicRun s x y p) (e : κ ≃ ι) :
    MonicRun s (x ∘ e) (fun k ↦ y k ∘ e) p := by
  have henni (k : ℕ) (q : ℝ[X]) : energy (x ∘ e) (fun i ↦ (y k (e i))^2) q =
      energy x (fun i ↦ (y k i)^2) q := e.sum_comp (fun i ↦ y k i^2*q.eval (x i)^2)
  refine ⟨fun k ↦ (e.sum_comp (fun i ↦ y k i^2)).trans (r.unit k),?_,?_,?_⟩
  · intro k; refine ⟨(r.minimum k).1,(r.minimum k).2.1,?_⟩
    intro q hq hd
    change energy _ (fun i ↦ (y k (e i))^2) _ ≤ energy _ (fun i ↦ (y k (e i))^2) _
    rw [henni,henni]; exact (r.minimum k).2.2 q hq hd
  · intro k; exact (henni k _).symm ▸ r.positive k
  · intro k i
    change y (k+1) (e i) = _ / Real.sqrt (energy _ (fun i ↦ (y k (e i))^2) _)
    rw [henni]; exact r.step k (e i)

theorem finite_parity {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 1 ≤ s) (hout : ¬(4 ≤ s ∧ s+4 ≤ Fintype.card ι)) (r : MonicRun s x y p) :
    ∀ j : Fin 2, ∃ v, Tendsto (fun k ↦ y (2*k+j.val)) atTop (𝓝 v) := by
  classical
  let B : ℝ := 1+∑ i, |x i|
  have hpos i : 0 < B+x i := by
    have hu := Finset.single_le_sum (f := fun j ↦ |x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    dsimp [B]; linarith [neg_abs_le (x i)]
  let e := (Fintype.equivFin ι).symm
  have rc := (r.shift B).reindex e
  intro j
  obtain ⟨v,hv⟩ := positive_convergence hs hout (fun i ↦ hpos (e i)) rc j
  exact ⟨v ∘ e.symm,tendsto_pi_nhds.mpr (fun i ↦ by
    simpa [Function.comp_def] using tendsto_pi_nhds.mp hv (e.symm i))⟩

theorem active_parity {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 1 ≤ s) (r : MonicRun s x y p)
    (S : Finset ℝ) (hS : ∀ i, y 0 i ≠ 0 → x i ∈ S)
    (hout : ¬(4 ≤ s ∧ s+4 ≤ S.card)) :
    ∀ j : Fin 2, ∃ v, Tendsto (fun k ↦ y (2*k+j.val)) atTop (𝓝 v) := by
  classical
  let T := SpectralNode x
  let A : Finset T := Finset.univ.filter (fun t ↦ compressedSpectralAmplitude x (y 0) t ≠ 0)
  let z k := compressSignedSpectral x (y 0) (y k)
  let d k (t : T) := (p k).eval t.val/Real.sqrt (energy x (fun i ↦ y k i^2) (p k))
  have step k i : y (k+1) i = d k (spectralNodeOf x i)*y k i := by rw [r.step]; dsimp [d,spectralNodeOf]; ring
  have hmul (k) : IsFiberwiseMultiple x (y 0) (y k) := by
    induction k with
    | zero => exact isFiberwiseMultiple_self ..
    | succ k ih => exact (compressSignedSpectral_mul ih (d k) (step k)).1
  have hzs k (t : T) (ht : t ∉ A) : z k t = 0 :=
    compressSignedSpectral_supported (hmul k) t (by simpa [A] using ht)
  have hsum k (f : ℝ → ℝ) : (∑ t : A, z k t.val^2 * f t.val.val) =
      ∑ i, y k i^2 * f (x i) := by
    have hz := compressSignedSpectral_supported (hmul k)
    have hh := aggregateSpectralWeight_lift hz
    rw [lift_compressSignedSpectral (hmul k)] at hh
    have hg := sum_aggregateSpectralWeight_mul x (spectralWeight (y k)) f
    rw [hh] at hg
    change ∑ t : A, z k t.val ^2*f t.val.val = _
    rw [Finset.sum_coe_sort A (fun t ↦ z k t^2*f t.val)]
    apply Eq.trans _ hg
    apply (Finset.sum_subset (Finset.subset_univ A) _).symm.symm
    intro t _ ht; simp [hzs k t ht]
  let a := fun t : A ↦ t.val.val
  let u := fun k (t : A) ↦ z k t.val
  have henergy k (q : ℝ[X]) : energy a (fun t ↦ u k t^2) q = energy x (fun i ↦ y k i^2) q :=
    hsum k (fun t ↦ q.eval t^2)
  have ru : MonicRun s a u p := by
    refine ⟨fun k ↦ ?_,fun k ↦ ⟨(r.minimum k).1,(r.minimum k).2.1,?_⟩,
      fun k ↦ (henergy k _).symm ▸ r.positive k,?_⟩
    · simpa [u,r.unit] using hsum k (fun _ ↦ 1)
    · intro q hq hd; rw [henergy,henergy]; exact (r.minimum k).2.2 q hq hd
    · intro k i; rw [henergy]
      change compressSignedSpectral x (y 0) (y (k+1)) i.val = _
      rw [(compressSignedSpectral_mul (hmul k) (d k) (step k)).2 i.val]
      dsimp [d,a,u,z]; ring
  have ha (t : A) : t.val.val ∈ S := by
    by_contra hn
    apply (Finset.mem_filter.mp t.property).2
    change Real.sqrt (spectralFiberSqMass x (y 0) t.val) = 0
    apply Real.sqrt_eq_zero_of_nonpos
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i hi
    have hit : spectralNodeOf x i = t.val := (Finset.mem_filter.mp hi).2
    have he := congrArg Subtype.val hit
    have hy : y 0 i = 0 := by_contra fun h ↦ hn (he ▸ hS i h)
    simp [hy]
  have hcard : Fintype.card A ≤ S.card := by
    let f (i : A) : S := ⟨_,ha i⟩
    have hinj : Function.Injective f := fun i j h ↦
      Subtype.ext (Subtype.ext (congrArg (fun t : ↥S ↦ t.val) h))
    simpa using Fintype.card_le_of_injective f hinj
  intro j
  obtain ⟨v,hv⟩ := finite_parity hs (by omega) ru j
  let v' (t : T) := if hi : t ∈ A then v ⟨t,hi⟩ else 0
  have hlim : Tendsto (fun k ↦ z (2*k+j.val)) atTop (𝓝 v') := by
    apply tendsto_pi_nhds.mpr
    intro t
    by_cases ht : t ∈ A
    · simpa [v',ht,u] using tendsto_pi_nhds.mp hv ⟨t,ht⟩
    · simp only [hzs _ _ ht,v',ht,dite_false]; exact tendsto_const_nhds
  refine ⟨liftSpectralFibers x (spectralFiberDirection x (y 0)) v',?_⟩
  simpa only [z,lift_compressSignedSpectral (hmul _),Function.comp_def] using
    (continuous_liftSpectralFibers x (spectralFiberDirection x (y 0))).continuousAt.tendsto.comp hlim

end ForsytheKrylov.Arnoldi
