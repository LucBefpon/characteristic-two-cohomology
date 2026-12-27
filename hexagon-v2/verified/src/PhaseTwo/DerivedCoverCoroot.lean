import PhaseTwo.DerivedCoverSimple

/-!
# Restriction of the covering to its maximal torus on all test algebras
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

variable {B : Type} [CommRing B] [Algebra K B] {Y : AffineGroup K B}
  {π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

open _root_.PhaseTwo.Rep
variable [IsAlgClosed K]

namespace Based
variable (q : Based d π)
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

open SplitMap

theorem over_all (t : Fin (Fintype.card (Node d)) → Rˣ) :
    (Hull.incl _).point (π.point (q.T.splitMap.hom R t)) =
      scTorusMap d R (t ∘ Fintype.equivFin (Node d)) := by
  let r := Fintype.card (Node d)
  let x := q.T.splitMap.hom (Laurent K r) (universal K r)
  have he (R : Type) [CommRing R] [Algebra K R] (t : Fin r → Rˣ) :
      Point.extend (eval K t) x = q.T.splitMap.hom R t := by
    change Point.extend _ (q.T.splitMap.hom _ _) = _
    rw [q.T.splitMap.natural]
    exact congrArg (q.T.splitMap.hom R) (tuple_eval t)
  rw [← he]
  apply sc_family_extend
  intro u
  change (Hull.incl _).point (π.point (Point.extend _ x)) = _
  rw [he,q.T.splitMap_ground,q.over]

def coroot (R : Type) [CommRing R] [Algebra K R] : (Node d → Rˣ) →* Y.Point R where
  toFun z := q.T.splitMap.hom R (z ∘ (Fintype.equivFin (Node d)).symm)
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

theorem coroot_over (z : Node d → Rˣ) :
    (Hull.incl _).point (π.point (q.coroot R z)) = scTorusMap d R z := by
  let e := Fintype.equivFin (Node d)
  change (Hull.incl _).point (π.point (q.T.splitMap.hom R (z ∘ e.symm))) = _
  rw [q.over_all]
  exact congrArg (scTorusMap d R) (funext fun i => congrArg z (e.symm_apply_apply i))

theorem coroot_natural (f : R →ₐ[K] S) (z : Node d → Rˣ) :
    Point.extend f (q.coroot R z) =
      q.coroot S (fun i => Units.map f.toRingHom.toMonoidHom (z i)) :=
  q.T.splitMap.natural _ _

theorem coroot_injective (R : Type) [CommRing R] [Algebra K R] :
    Function.Injective (q.coroot R) := by
  let e := Fintype.equivFin (Node d)
  intro z w h
  have he : z ∘ e.symm = w ∘ e.symm := q.T.splitMap_closed.1 R h
  funext i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun he (e i)

theorem coroot_ker (z : Node d → Rˣ) :
    π.point (q.coroot R z) = 1 ↔ scTorusMap d R z = 1 := by
  rw [← q.coroot_over,← map_one ((Hull.incl (_root_.commutator (G.Point K))).point (R := R))]
  exact (Hull.point_inj _).eq_iff.symm

theorem coroot_range (R : Type) [CommRing R] [Algebra K R] :
    (q.coroot R).range = (q.T.splitMap.hom R).range := by
  let e := Fintype.equivFin (Node d)
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨z ∘ e,congrArg (q.T.splitMap.hom R)
    (funext fun i => congrArg z (e.apply_symm_apply i))⟩

end Based
end
end PhaseTwo.DerivedCover

