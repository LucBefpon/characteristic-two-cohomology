import CharTwo.FamilyPeriodic
import CharTwo.FamilyFreePID

/-!
# Splitting a one-periodic complex over a PID

Choose sections of the differential onto its image and of cycles onto
homology. The two splittings produce a linear homotopy between the
identity and the projection to homology followed by chosen representatives.
No finiteness assumption enters either splitting.
-/
namespace CharTwo.Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {B : Type*} {P : Type*} [CommRing B] [CommRing P] [Algebra B P]


namespace Periodic
variable {u : B} (D : Periodic B P u)


structure Contraction where
  pick : D.H →ₗ[B] D.cycles
  read : P →ₗ[B] D.H
  homotopy : P →ₗ[B] P
  lift : ∀ a, D.cls (pick a) = a
  restrict : ∀ z : D.cycles, read z.val = D.cls z
  contract : ∀ x : P, (pick (read x)).val + D.d (homotopy x) + homotopy (D.d x) = x

theorem splits [Module.Projective B (LinearMap.range D.d)] [Module.Projective B D.H] :
    Nonempty (Contraction D) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property D.d.rangeRestrict LinearMap.id
    D.d.surjective_rangeRestrict
  obtain ⟨r,hr⟩ := Module.projective_lifting_property D.cls.toLinearMap LinearMap.id D.onto
  have sec (x : LinearMap.range D.d) : D.d (s x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  have rep (a : D.H) : D.cls (r a) = a := LinearMap.congr_fun hr a
  let Z : P →ₗ[B] D.cycles :=
    (LinearMap.id - s.comp D.d.rangeRestrict).codRestrict D.cycles.toSubmodule (by
      intro x
      change D.d (x - s (D.d.rangeRestrict x)) = 0
      rw [map_sub,sec,sub_eq_zero]
      rfl)
  have Zval (x : P) : (Z x).val = x - s (D.d.rangeRestrict x) := rfl
  have Zcycle (z : D.cycles) : Z z.val = z := by
    apply Subtype.ext
    rw [Zval,show D.d.rangeRestrict z.val = 0 from Subtype.ext (D.d_cycle z),map_zero,sub_zero]
  let p := D.cls.toLinearMap.comp Z
  have restrict (z : D.cycles) : p z.val = D.cls z := congrArg D.cls (Zcycle z)
  let w : P →ₗ[B] LinearMap.range D.d :=
    (D.cycles.val.toLinearMap.comp (Z - r.comp p)).codRestrict (LinearMap.range D.d) (by
      intro x
      apply (D.eq_iff (z := Z x) (w := r (p x))).mp
      exact (rep _).symm)
  have wval (x : P) : (w x).val = (Z x).val - (r (p x)).val := rfl
  have wd (x : P) : w (D.d x) = D.d.rangeRestrict x := by
    let z : D.cycles := ⟨D.d x,D.sq x⟩
    apply Subtype.ext
    change (w z.val).val = z.val
    rw [wval,Zcycle,restrict,show D.cls z = 0 from D.boundary x,map_zero]
    exact sub_zero _
  refine ⟨r,p,s.comp w,rep,restrict,?_⟩
  intro x
  change (r (p x)).val + D.d (s (w x)) + s (w (D.d x)) = x
  rw [sec,wval,add_sub_cancel,Zval,wd,sub_add_cancel]

theorem contraction [IsDomain B] [IsPrincipalIdealRing B] [Module.Free B P] [Module.Free B D.H] :
    Nonempty (Contraction D) := by
  let := submodule_free (LinearMap.range D.d)
  exact D.splits

namespace Contraction
variable {D} (c : Contraction D)

def incl : D.H →ₗ[B] P := D.cycles.val.toLinearMap.comp c.pick

theorem incl_cycle (x : D.H) : D.d (c.incl x) = 0 := D.d_cycle (c.pick x)

theorem read_incl (x : D.H) : c.read (c.incl x) = x :=
  (c.restrict (c.pick x)).trans (c.lift x)

theorem read_boundary (x : P) : c.read (D.d x) = 0 :=
  (c.restrict ⟨_,D.sq x⟩).trans (D.boundary x)

end Contraction
end Periodic
end
end CharTwo.Family
