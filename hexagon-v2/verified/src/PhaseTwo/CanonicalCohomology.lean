import PhaseTwo.CanonicalTruncate

/-!
# Extension and extraction on local cohomology

The scalar maps pass to the quotient by homogeneous boundaries. At
resolution degree zero there is no incoming differential.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)


section Quotient
variable {M : Type} [AddCommGroup M]
    (f : cycles U n j →+ M)
    (hf : ∀ x : cycles U n j, cls U n j x = 0 → f x = 0)

def through : LocalCohomology U n j →+ M :=
  f.comp ((cls U n j).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cls_surjective U n j))).choose.toAddMonoidHom

include hf in
theorem through_cls (x : cycles U n j) : through f (cls U n j x) = f x := by
  let u := (cls U n j).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cls_surjective U n j))
  have he : cls U n j (u.choose (cls U n j x)) = cls U n j x :=
    LinearMap.congr_fun u.choose_spec (cls U n j x)
  have hz := hf (u.choose (cls U n j x) - x) (by rw [map_sub,he,sub_self])
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

end Quotient

include p in
theorem Compatible.up_incoming {x : I K R n} (hx : x ∈ incoming U n j) :
    up h n x ∈ incoming V n j := by
  cases n with
  | zero =>
    rw [incoming_zero,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [incoming_succ] at hx ⊢
    exact ⟨p.up_degree hx.1,p.up_torsion hx.2⟩

include p in
theorem Compatible.down_incoming (u : Module.Dual K L) {x : I L S n}
    (hx : x ∈ incoming V n j) : down h u n x ∈ incoming U n j := by
  cases n with
  | zero =>
    rw [incoming_zero,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [incoming_succ] at hx ⊢
    exact ⟨p.down_degree u hx.1,p.down_torsion u hx.2⟩

def Compatible.cycleUp (n : ℕ) (j : ℤ) : cycles U n j →+ cycles V n j :=
  AddMonoidHom.mk' (fun x => ⟨up h (n+1) x.val,
    ⟨p.up_degree x.property.1.1,p.up_torsion x.property.1.2⟩,by
      change differential L S (n+1) (up h (n+1) x.val) = 0
      rw [← up_d,((mem_cycles U).mp x.property).2,map_zero]⟩)
    (fun x y => Subtype.ext ((up h (n+1)).map_add x.val y.val))

def Compatible.cycleDown (u : Module.Dual K L) (n : ℕ) (j : ℤ) : cycles V n j →+ cycles U n j :=
  AddMonoidHom.mk' (fun x => ⟨down h u (n+1) x.val,
    ⟨p.down_degree u x.property.1.1,p.down_torsion u x.property.1.2⟩,by
      change differential K R (n+1) (down h u (n+1) x.val) = 0
      rw [← down_d,((mem_cycles V).mp x.property).2,map_zero]⟩)
    (fun x y => Subtype.ext (map_add (down h u (n+1)) x.val y.val))

def Compatible.localUp (n : ℕ) (j : ℤ) : LocalCohomology U n j →+ LocalCohomology V n j :=
  through ((cls V n j).toAddMonoidHom.comp (p.cycleUp n j))

def Compatible.localDown (u : Module.Dual K L) (n : ℕ) (j : ℤ) :
    LocalCohomology V n j →+ LocalCohomology U n j :=
  through ((cls U n j).toAddMonoidHom.comp (p.cycleDown u n j))

theorem Compatible.up_cls (x : cycles U n j) :
    p.localUp n j (cls U n j x) = cls V n j (p.cycleUp n j x) := by
  refine through_cls _ ?_ x
  intro z hz
  obtain ⟨y,hy,he⟩ := (cls_zero_iff U z).mp hz
  apply (cls_zero_iff V (p.cycleUp n j z)).mpr
  exact ⟨_,p.up_incoming hy,by rw [← up_d,he];rfl⟩

theorem Compatible.down_cls (u : Module.Dual K L) (x : cycles V n j) :
    p.localDown u n j (cls V n j x) = cls U n j (p.cycleDown u n j x) := by
  refine through_cls _ ?_ x
  intro z hz
  obtain ⟨y,hy,he⟩ := (cls_zero_iff V z).mp hz
  apply (cls_zero_iff U (p.cycleDown u n j z)).mpr
  exact ⟨_,p.down_incoming u hy,by rw [← down_d,he];rfl⟩

theorem Compatible.up_smul (c : K) (x : LocalCohomology U n j) :
    p.localUp n j (c • x) = algebraMap K L c • p.localUp n j x := by
  obtain ⟨z,rfl⟩ := cls_surjective U n j x
  rw [← map_smul,p.up_cls,p.up_cls,← map_smul]
  exact congrArg (cls V n j) (Subtype.ext (up_scale h _ _ z.val))

theorem Compatible.down_up (u : Module.Dual K L) (c : L) (x : LocalCohomology U n j) :
    p.localDown u n j (c • p.localUp n j x) = u c • x := by
  obtain ⟨z,rfl⟩ := cls_surjective U n j x
  rw [p.up_cls,← map_smul (cls V n j),p.down_cls,← map_smul (cls U n j)]
  exact congrArg (cls U n j) (Subtype.ext (CanonicalField.down_up h u _ c z.val))

end
end PhaseTwo.CanonicalField
