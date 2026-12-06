module

public import Krylov.MixedRoots
public import Krylov.MixedDerivatives

@[expose] public section

namespace KrylovAnalysis.Mixed
open Polynomial Filter
open scoped Topology BigOperators

def level (pos : Bool) : ℝ := if pos then 1 else -1

noncomputable def branch (pos : Bool) (j : Fin 8) (q : ℝ) : ℝ := by
  classical
  exact if h : ∃ u, Holds (boxAt wholeInputs pos j) u ∧ phaseProduct u q = level pos then
    Classical.choose h else 0

theorem branch_spec (q : ℝ) (h : Holds wholeInputs[1]! q) (pos : Bool) (j : Fin 8) :
    Holds (boxAt wholeInputs pos j) (branch pos j q) ∧ phaseProduct (branch pos j q) q = level pos := by
  have e : ∃ u, Holds (boxAt wholeInputs pos j) u ∧ phaseProduct u q = level pos := by
    have ex := whole_roots q h (bracketIndex pos j)
    cases pos <;> simpa [bracketIndex,boxAt,level,j.isLt] using ex
  rw [branch,dite_eq_left e]
  exact Classical.choose_spec e

private theorem unique_at_index (pos : Bool) {i j : Fin 8} {x : ℝ}
    (hi : Holds (boxAt wholeInputs pos i) x) (hj : Holds (boxAt wholeInputs pos j) x) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have gap : ((boxAt wholeInputs pos i).hi:ℝ) < (boxAt wholeInputs pos j).lo := by
      exact_mod_cast wholeOrdered pos i j h
    exact (not_lt_of_ge (le_trans hj.1 hi.2)) gap
  · have gap : ((boxAt wholeInputs pos j).hi:ℝ) < (boxAt wholeInputs pos i).lo := by
      exact_mod_cast wholeOrdered pos j i h
    exact (not_lt_of_ge (le_trans hi.1 hj.2)) gap

theorem branch_unique (q : ℝ) (hq : Holds wholeInputs[1]! q) (pos : Bool) (j : Fin 8) (u : ℝ)
    (ub : Holds (boxAt wholeInputs pos j) u) (hu : phaseProduct u q = level pos) :
    u = branch pos j q := by
  obtain ⟨rs,_,hb,he⟩ := simpleWholeRoots q hq pos
  let p := levelPoly q (level pos)
  have hd : p ≠ 0 := by
    intro h
    have d := levelPoly_natDegree q (level pos)
    change p.natDegree = 8 at d
    simp [h] at d
  have atj (z : ℝ) (zb : Holds (boxAt wholeInputs pos j) z) (zr : phaseProduct z q = level pos) :
      z=rs j := by
    have m : z ∈ p.roots := (mem_roots hd).2 (by rw [show p=levelPoly q (level pos) from rfl,IsRoot,levelPoly_eval,zr,sub_self])
    change z ∈ (levelPoly q (if pos then 1 else -1)).roots at m
    rw [he] at m
    have m' : z ∈ (Finset.univ.image rs : Finset ℝ) := m
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp m'
    exact congrArg rs (unique_at_index pos (hb k) zb)
  obtain ⟨bb,br⟩ := branch_spec q hq pos j
  exact (atj u ub hu).trans (atj _ bb br).symm

theorem branch_multiplicity (q : ℝ) (hq : Holds wholeInputs[1]! q) (pos : Bool) (j : Fin 8) :
    (levelPoly q (level pos)).rootMultiplicity (branch pos j q) = 1 := by
  classical
  obtain ⟨rs,mono,hb,he⟩ := simpleWholeRoots q hq pos
  obtain ⟨_,br⟩ := branch_spec q hq pos j
  let p := levelPoly q (level pos)
  have hd : p ≠ 0 := by
    intro h
    have d := levelPoly_natDegree q (level pos)
    change p.natDegree=8 at d
    simp [h] at d
  have hm : branch pos j q ∈ p.roots := (mem_roots hd).2 (by
    change (levelPoly q (level pos)).eval _ = 0
    rw [levelPoly_eval,br,sub_self])
  change branch pos j q ∈ (levelPoly q (if pos then 1 else -1)).roots at hm
  change (levelPoly q (if pos then 1 else -1)).rootMultiplicity _ = 1
  rw [← count_roots,he]
  rw [he] at hm
  exact Multiset.count_eq_one_of_mem ((Finset.univ.image rs).nodup) hm

theorem branch_simple (q : ℝ) (hq : Holds wholeInputs[1]! q) (pos : Bool) (j : Fin 8) :
    (levelPoly q (level pos)).derivative.eval (branch pos j q) ≠ 0 := by
  let p := levelPoly q (level pos)
  let u := branch pos j q
  have pm : p.rootMultiplicity u = 1 := branch_multiplicity q hq pos j
  have hp : p.IsRoot u := by
    change (levelPoly q (level pos)).eval _ = 0
    rw [levelPoly_eval,(branch_spec q hq pos j).2,sub_self]
  intro h
  have two : 1 < p.rootMultiplicity u := by
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative (n:=1)
    · intro z
      have hz : p.rootMultiplicity u = 0 := by simp [z]
      omega
    · intro m hm
      interval_cases m
      · exact hp
      · exact h
  omega

noncomputable def fixedPoly : ℝ[X] :=
  (X+C (380/100))*(X+C (230/100))*(X+C (185/100))*(X+C (34/100))*
    (X-C (67/100))*(X-C (150/100))*(X-C (220/100))

theorem phase_factor (u q : ℝ) : phaseProduct u q = fixedPoly.eval u * (u-q) := by
  simp [phaseProduct,fixedPoly]

theorem levelPoly_factor (q l : ℝ) : levelPoly q l = fixedPoly * (X-C q) - C l := by
  apply Polynomial.funext
  intro u
  simp [levelPoly_eval,phase_factor]

theorem levelPoly_deriv (u q l : ℝ) : (levelPoly q l).derivative.eval u =
    fixedPoly.derivative.eval u * (u-q) + fixedPoly.eval u := by
  simp [levelPoly_factor,derivative_mul]

def Inside (b : Band) (x : ℝ) : Prop := (b.lo:ℝ)<x*(scale:ℝ) ∧ x*(scale:ℝ)<(b.hi:ℝ)

private theorem inside_mem {b : Band} {x : ℝ} (h : Inside b x) :
    {z | Inside b z} ∈ 𝓝 x := by
  exact (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
    (isOpen_lt (continuous_id.mul_const _) continuous_const) |>.mem_nhds h

theorem inside_holds {b : Band} {x : ℝ} (h : Inside b x) : Holds b x := ⟨h.1.le,h.2.le⟩

/-- The ordered real roots have the implicit derivative throughout the
interior of the certified q interval; the derivative is obtained without an
assumed differentiable root selection. -/
theorem branch_analytic_and_deriv (q : ℝ) (hq : Inside wholeInputs[1]! q) (pos : Bool) (j : Fin 8) :
    let u := branch pos j q
    AnalyticAt ℝ (branch pos j) q ∧ HasStrictDerivAt (branch pos j)
      (fixedPoly.eval u / (fixedPoly.derivative.eval u * (u-q) + fixedPoly.eval u)) q := by
  let l := level pos
  let u := branch pos j q
  let b := boxAt wholeInputs pos j
  have qh := inside_holds hq
  obtain ⟨hu,root⟩ := branch_spec q qh pos j
  have e : fixedPoly.eval u * (u-q) = l := by simpa only [u,l,← phase_factor] using root
  have ln : l ≠ 0 := by cases pos <;> norm_num [l,level]
  have bn : fixedPoly.eval u ≠ 0 := fun h => ln (by rw [← e,h,zero_mul])
  have sn : fixedPoly.derivative.eval u * (u-q) + fixedPoly.eval u ≠ 0 := by
    rw [← levelPoly_deriv u q l]
    exact branch_simple q qh pos j
  let g := fun z : ℝ => z-l/(fixedPoly.eval z)
  let sp := (fixedPoly.derivative.eval u*(u-q)+fixedPoly.eval u) / fixedPoly.eval u
  have gn : sp ≠ 0 := div_ne_zero sn bn
  have gu : g u = q := by dsimp [g]; rw [← e]; field_simp; ring
  have gd : HasStrictDerivAt g sp u := by
    have h₀ := (hasStrictDerivAt_id u).sub ((hasStrictDerivAt_const u l).div (fixedPoly.hasStrictDerivAt u) bn)
    convert h₀ using 1
    · rfl
    · change (fixedPoly.derivative.eval u*(u-q)+fixedPoly.eval u) / fixedPoly.eval u = _
      rw [← e]
      field_simp
      ring
  have uinside : Inside b u := by
    apply root_interior (bothTrue rootBrackets).1 (bracketIndex pos j) q u qh hu
    cases pos <;> simpa [bracketIndex,j.isLt,level,u] using root
  have qnear : ∀ᶠ z in 𝓝 u, Inside wholeInputs[1]! (g z) := by
    change g ⁻¹' {z | Inside wholeInputs[1]! z} ∈ 𝓝 u
    apply gd.hasDerivAt.continuousAt.preimage_mem_nhds
    rw [gu]
    exact inside_mem hq
  have bnear : ∀ᶠ z in 𝓝 u, fixedPoly.eval z ≠ 0 :=
    (fixedPoly.continuous.continuousAt.eventually_ne bn)
  have left : ∀ᶠ z in 𝓝 u, branch pos j (g z) = z := by
    filter_upwards [inside_mem uinside,qnear,bnear] with z zb zq zn
    apply (branch_unique (g z) (inside_holds zq) pos j z (inside_holds zb) ?_).symm
    rw [phase_factor]
    change fixedPoly.eval z * (z - (z - l / fixedPoly.eval z)) = l
    field_simp
    ring
  have invDer := gd.to_local_left_inverse gn left
  rw [gu] at invDer
  have pb : AnalyticAt ℝ (fun z : ℝ => fixedPoly.eval z) u := by
    simp [fixedPoly]
    fun_prop
  have ga : AnalyticAt ℝ g u := analyticAt_id.sub (analyticAt_const.div pb bn)
  have leftEq : (branch pos j ∘ g) =ᶠ[𝓝 u] id := left
  have comp : AnalyticAt ℝ ((branch pos j) ∘ g) u := analyticAt_id.congr leftEq.symm
  have slope : deriv g u ≠ 0 := gd.hasDerivAt.deriv.symm ▸ gn
  have loc := (analyticAt_comp_iff_of_deriv_ne_zero ga slope).mp comp
  rw [gu] at loc
  exact ⟨loc,by simpa only [sp,inv_div] using invDer⟩

theorem branch_strict_deriv (q : ℝ) (hq : Inside wholeInputs[1]! q) (pos : Bool) (j : Fin 8) :
    let u := branch pos j q
    HasStrictDerivAt (branch pos j)
      (fixedPoly.eval u / (fixedPoly.derivative.eval u * (u-q) + fixedPoly.eval u)) q :=
  (branch_analytic_and_deriv q hq pos j).2

#print axioms branch_strict_deriv

end KrylovAnalysis.Mixed
