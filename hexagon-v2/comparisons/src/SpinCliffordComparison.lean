import SpinCliffordFunctor
import SpinCliffordDescent

/-!
# Identification as group functors with the vector action and its scalar kernel
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open CharTwo.OrbitOpen
variable [CharP K 2] {π : G.Hom (special K n alt)}

/-- A single equivalence of functors with every map of test algebras, conjugation
on the actual vectors in the full algebra, and the exact kernel parameter. -/
structure Identification (a : Axis π) where
  equiv : ∀ (T : Type) [CommRing T] [Algebra K T], G.Point T ≃* Spin n alt T
  natural : ∀ {T U : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    (u : T →ₐ[K] U) (x : G.Point T),
    equiv U (Point.extend u x) = transport u (equiv T x)
  action : ∀ {T : Type} [CommRing T] [Algebra K T] (x : G.Point T) (v : Space n alt T),
    (equiv T x).val * ι v * reversal (equiv T x).val = ι ((toMatrix (π.point x)).mulVec v)
  scalar : ∀ {T : Type} [CommRing T] [Algebra K T] {r : T} (hr : r^2 = 1),
    (equiv T (a.point r hr)).val = algebraMap T (algebra n alt T) r

namespace Identification
variable {a : Axis π} (e : Identification a)

def coordinates : (spinFunctor K n alt).Coordinates A where
  chart T _ _ :=
    { toFun := fun x => e.equiv T ⟨x⟩
      invFun := fun z => ((e.equiv T).symm z).eval
      left_inv := fun x => congrArg Point.eval ((e.equiv T).symm_apply_apply ⟨x⟩)
      right_inv := fun z => (e.equiv T).apply_symm_apply z }
  natural u x := e.natural u ⟨x⟩

/-- The induced Hopf algebra has the original multiplication law. -/
def iso : e.coordinates.groupScheme.Isomorphism G where
  hom :=
    { pull := AlgHom.id K A
      product := by
        intro T _ _ x y
        apply (e.equiv T).injective
        rw [map_mul]
        exact map_mul (e.coordinates.points T) x y }
  inv :=
    { pull := AlgHom.id K A
      product := by
        intro T _ _ x y
        apply (e.coordinates.points T).injective
        rw [map_mul]
        exact map_mul (e.equiv T) x y }
  left := Hom.ext (AlgHom.ext fun _ => rfl)
  right := Hom.ext (AlgHom.ext fun _ => rfl)

def vector : Spin n alt R →* (special K n alt).Point R :=
  π.point.comp (e.equiv R).symm.toMonoidHom

theorem vector_equiv (x : G.Point R) : e.vector (e.equiv R x) = π.point x :=
  congrArg π.point ((e.equiv R).symm_apply_apply x)

theorem vector_action (z : Spin n alt R) (v : Space n alt R) :
    z.val * ι v * reversal z.val = ι ((toMatrix (e.vector z)).mulVec v) := by
  obtain ⟨x,rfl⟩ := (e.equiv R).surjective z
  rw [e.vector_equiv]
  exact e.action x v

theorem vector_natural (u : R →ₐ[K] S) (z : Spin n alt R) :
    e.vector (transport u z) = Point.extend u (e.vector z) := by
  obtain ⟨x,rfl⟩ := (e.equiv R).surjective z
  rw [← e.natural,e.vector_equiv,e.vector_equiv]
  rfl

theorem kernel (z : Spin n alt R) :
    e.vector z = 1 ↔ ∃ r : R, r^2 = 1 ∧ z.val = algebraMap R (algebra n alt R) r := by
  obtain ⟨x,rfl⟩ := (e.equiv R).surjective z
  rw [e.vector_equiv,a.kernel]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r,hr,e.scalar hr⟩
  rintro ⟨r,hr,h⟩
  exact ⟨r,hr,(e.equiv R).injective (Subtype.ext ((e.scalar hr).trans h.symm))⟩

theorem fppf_lift (hπ : Fppf π.pull.toRingHom) (y : (special K n alt).Point R) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : R →ₐ[K] T),
      Fppf u.toRingHom ∧ ∃ z : Spin n alt T, e.vector z = Point.extend u y := by
  obtain ⟨T,_,_,u,v,hu,hc⟩ := Rep.fppf_square hπ y.eval
  exact ⟨T,_,_,u,hu,e.equiv T ⟨v⟩,(e.vector_equiv _).trans (Point.ext hc.square.symm)⟩

end Identification

variable [IsAlgClosed K] [Algebra.FiniteType K A] {red : G.Reductive} {V : Small.Family G n alt}

theorem identify_model (m : Model π) (a : Axis π) (hn : 0 < n) (red : G.Reductive)
    (hπ : CentralIsogeny π) (hs : (special K n alt).Smooth) (hf : Full K n alt) :
    Nonempty (Identification a) := by
  let e (T : Type) [CommRing T] [Algebra K T] : G.Point T ≃* Spin n alt T :=
    MulEquiv.ofBijective (m.hom red) (m.spin_bijective a hπ hn hs hf red)
  refine ⟨⟨e,?_,fun x v => m.action red x v,?_⟩⟩
  · intro T U _ _ _ _ u x
    apply coord_injective
    change coord (m.hom red (Point.extend u x)) = coord (transport u (m.hom red x))
    rw [coord_transport,m.coord_hom,m.coord_hom,m.natural]
  intro T _ _ r hr
  apply Subtype.ext
  change (m.hom red (a.point r hr)).val.val = algebraMap T (Blocks n T) r
  rw [coord_diag,m.coord_hom,m.on_axis a hπ hn hs hf hr,
    map_smul,map_one,Algebra.algebraMap_eq_smul_one]

theorem identify (h : SplitCover red V) (a : Axis (projection red V)) (hn : 0 < n)
    (hc : DerivedCover.SimplyConnected G) : Nonempty (Identification a) := by
  obtain ⟨m⟩ := Graph.ascent (projection red V) red hc
  exact identify_model m a hn red h.cover h.reductive.smooth h.full

theorem manuscript_action {a : Axis (projection red V)} (e : Identification a)
    [CharP R 2] (x : G.Point R) (v : Space n alt R) :
    (e.equiv R x).val * ι v * reversal (e.equiv R x).val = ι ((V.ρ R x).mulVec v) := by
  rw [e.action,projection_eq]

#print axioms identify_model
#print axioms identify
#print axioms manuscript_action
#print axioms Identification.iso
#print axioms Identification.kernel

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
