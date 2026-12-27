import PhaseTwo.SemisimpleUniversal

/-!
# Functoriality of the scheme-theoretic derived group

A homomorphism preserves commutators over every coefficient ring.
Factoring its restriction gives the unique morphism between the
represented derived groups and is compatible with scalar extension.
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

variable {D E R : Type}
    [CommRing D] [Algebra K D] [CommRing E] [Algebra K E] [CommRing R] [Algebra K R]
    {G : AffineGroup K D} {J : AffineGroup K E} {W : AffineGroup K R}
    [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K D]
    [Algebra.FiniteType K E]

open _root_.PhaseTwo.Commutator

omit [Algebra.FiniteType K E] in
theorem derived_factor (r : G.Reductive) (s : H.Reductive) (f : G.Hom H) :
    ∃! u : (group r).Hom (group s), (incl s).comp u = f.comp (incl r) := by
  apply (closed s).factor
  rw [points]
  intro a ha
  have h : f.pull a ∈ ideal G := by
    rw [mem]
    intro S _ _ y hy
    exact mem.mp ha S (f.point y) (sends f.point hy)
  exact (points r ((incl r).point (group r).generic)).mp ⟨_,rfl⟩ h

def derivedMap (r : G.Reductive) (s : H.Reductive) (f : G.Hom H) :
    (group r).Hom (group s) := (derived_factor r s f).exists.choose

omit [Algebra.FiniteType K E] in
theorem derivedMap_commute (r : G.Reductive) (s : H.Reductive) (f : G.Hom H) :
    (incl s).comp (derivedMap r s f) = f.comp (incl r) :=
  (derived_factor r s f).exists.choose_spec

omit [Algebra.FiniteType K E] [Algebra.FiniteType K A] in
theorem derivedMap_id (r : G.Reductive) : derivedMap r r (Hom.id G) = Hom.id (group r) := by
  apply (closed r).cancel
  rw [derivedMap_commute]
  rfl

theorem derivedMap_comp (r : G.Reductive) (s : H.Reductive) (t : J.Reductive)
    (f : G.Hom H) (g : H.Hom J) :
    derivedMap r t (g.comp f) = (derivedMap s t g).comp (derivedMap r s f) := by
  apply (closed t).cancel
  rw [derivedMap_commute]
  change _ = ((incl t).comp (derivedMap s t g)).comp (derivedMap r s f)
  rw [derivedMap_commute]
  change _ = g.comp ((incl s).comp (derivedMap r s f))
  rw [derivedMap_commute]
  rfl

omit [Algebra.FiniteType K E] in
theorem derivedMap_scalar [CharP L 2] (r : G.Reductive) (s : H.Reductive) (f : G.Hom H)
    {e : ((group r).extendField L).Isomorphism (group (r.extendField L))}
    {d : ((group s).extendField L).Isomorphism (group (s.extendField L))}
    (he : (incl (r.extendField L)).comp e.hom = (incl r).scalarExtension L)
    (hd : (incl (s.extendField L)).comp d.hom = (incl s).scalarExtension L) :
    d.hom.comp ((derivedMap r s f).scalarExtension L) =
      (derivedMap (r.extendField L) (s.extendField L) (f.scalarExtension L)).comp e.hom := by
  apply (closed (s.extendField L)).cancel
  change ((incl (s.extendField L)).comp d.hom).comp ((derivedMap r s f).scalarExtension L) =
    ((incl (s.extendField L)).comp
      (derivedMap (r.extendField L) (s.extendField L) (f.scalarExtension L))).comp e.hom
  rw [hd,← field_comp,derivedMap_commute,field_comp,derivedMap_commute]
  change _ = (f.scalarExtension L).comp ((incl (r.extendField L)).comp e.hom)
  rw [he]

end PhaseTwo.CoverField
