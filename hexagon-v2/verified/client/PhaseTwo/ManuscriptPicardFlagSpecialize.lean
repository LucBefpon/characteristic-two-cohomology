import PhaseTwo.ManuscriptPicardFlagJets

/-!
# Stability of the one-flag test after enlarging the geometric field

The hypothesis can be checked at one element in the standard
unipotent radical, on ordinary points and on tangent vectors at the
identity. The dual-number version persists under any further field
extension by finite generation and the Nullstellensatz.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

namespace Incidence

open CharTwo.Symbol.Jets

/-- Every flag through the element is the standard flag. -/
def Standard (i : N.Hom G) (j : H.Hom G) (x : G.Point T) : Prop :=
  ∀ g : G.Point T, Admits i x g → g ∈ (j.point (R := T)).range

/-- An infinitesimal flag through the constant element cannot move. -/
def Rigid (i : N.Hom G) (j : H.Hom G) (x : G.Point L) : Prop :=
  ∀ g : G.Point (Trunc L 2), Point.extend (DualTest.origin K L) g = 1 →
    Admits i (Point.extend (constant K L) x) g → g ∈ (j.point (R := Trunc L 2)).range

theorem range_extend {g : G.Point T} (h : g ∈ (j.point (R := T)).range) (f : T →ₐ[K] S) :
    Point.extend f g ∈ (j.point (R := S)).range := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨Point.extend f u,rfl⟩

theorem range_reflect {g : G.Point T} (hj : j.ClosedImmersion)
    {f : T →ₐ[K] S} (hf : Function.Injective f)
    (h : Point.extend f g ∈ (j.point (R := S)).range) : g ∈ (j.point (R := T)).range := by
  apply (hj.points _).mpr
  intro a ha
  exact hf (((hj.points _).mp h ha).trans (map_zero _).symm)

theorem Admits.reflect {x g : G.Point T} (hi : i.ClosedImmersion)
    {f : T →ₐ[K] S} (hf : Function.Injective f)
    (h : Admits i (Point.extend f x) (Point.extend f g)) : Admits i x g := by
  apply range_reflect hi hf
  rw [map_mul,map_mul,map_inv]
  exact h

theorem Standard.dual [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] (u : Upper p i)
    (hj : j.ClosedImmersion) (hs : SmoothConnected H) (hn : Normalizes i j)
    {x : G.Point L} (h : Standard i j x) (hr : Rigid i j x) :
    Standard i j (Point.extend (constant K L) x) := by
  intro g hg
  have he (y : G.Point L) :
      Point.extend (DualTest.origin K L) (Point.extend (constant K L) y) = y :=
    Point.ext (AlgHom.ext fun _ => value_constant _)
  have hd := hg.extend (DualTest.origin K L)
  rw [he] at hd
  let b := Point.extend (constant K L) (Point.extend (DualTest.origin K L) g)
  have hb : b ∈ (j.point (R := Trunc L 2)).range := range_extend (h _ hd) _
  have hm := hg.flag ((j.point (R := Trunc L 2)).range.inv_mem hb) (normalizes_all u hj hs hn)
  have ht : Point.extend (DualTest.origin K L) (g*b⁻¹) = 1 := by
    rw [map_mul,map_inv,show Point.extend (DualTest.origin K L) b = _ from he _,mul_inv_cancel]
  have hh := (j.point (R := Trunc L 2)).range.mul_mem (hr _ ht hm) hb
  rwa [inv_mul_cancel_right] at hh

theorem Standard.fibre {x : G.Point L} (h : Standard i j (Point.extend (constant K L) x)) :
    Fibre i j x := fun _ _ hg hh =>
  (j.point (R := Trunc L 2)).range.mul_mem ((j.point (R := Trunc L 2)).range.inv_mem (h _ hg)) (h _ hh)

theorem point_scalar (f : T →ₐ[K] R) (x : G.Point T) :
    Point.extend (jet f) (Point.extend (scalar K) x) =
      Point.extend (scalar K) (Point.extend f x) :=
  Point.ext (AlgHom.ext fun _ => jet_scalar _ _)

variable [Algebra L R] [IsScalarTower K L R] [IsAlgClosed L]

theorem specialize_zero [IsReduced R] [Algebra.FiniteType L R] (x : Trunc R 2)
    (h : ∀ f : R →ₐ[L] L, jet (f.restrictScalars K) x = 0) : x = 0 := by
  have he (a : R) (ha : ∀ f : R →ₐ[L] L, f a = 0) : a = 0 :=
    IsNilpotent.eq_zero ((Vertex.vanishes_iff_radical L ⊥ a).mp (fun f _ => ha f))
  apply dualTest_ext (K := K)
  · rw [map_zero]
    apply he
    intro f
    change f.restrictScalars K _ = _
    rw [← jet_value,h,map_zero]
  rw [map_zero]
  apply he
  intro f
  change f.restrictScalars K _ = _
  rw [← jet_slope,h,map_zero]

theorem Standard.algebra [IsReduced R] [Algebra.FiniteType L R]
    {x : G.Point L} (d : Standard i j (Point.extend (constant K L) x))
    (hj : j.ClosedImmersion) :
    Standard i j (Point.extend (scalar K) (Point.extend (IsScalarTower.toAlgHom K L R) x)) := by
  intro g hg
  apply (hj.points _).mpr
  intro a ha
  apply specialize_zero (K := K) (L := L)
  intro f
  have h := hg.extend (jet (f.restrictScalars K))
  rw [point_scalar] at h
  have he : Point.extend (f.restrictScalars K) (Point.extend (IsScalarTower.toAlgHom K L R) x) = x :=
    Point.ext (AlgHom.ext fun a => (f.commutes (x.eval a)).trans (Algebra.algebraMap_self_apply _))
  rw [he] at h
  exact (hj.points _).mp (d _ h) ha

theorem Standard.extend [IsReduced R] [Algebra.FiniteType K A]
    {x : G.Point L} (d : Standard i j (Point.extend (constant K L) x))
    (hi : i.ClosedImmersion) (hj : j.ClosedImmersion) :
    Standard i j (Point.extend (scalar K) (Point.extend (IsScalarTower.toAlgHom K L R) x)) := by
  intro g hg
  obtain ⟨U,hU,y,rfl⟩ := descend_point (L := L) g
  let f := U.val.restrictScalars K
  let : IsReduced U := (isReduced_iff U).mpr (fun _ h => Subtype.ext ((h.map U.val).eq_zero))
  have hf : Function.Injective (jet f) := jet_injective (show Function.Injective f from Subtype.val_injective)
  have he : Admits i (Point.extend (scalar K) (Point.extend (IsScalarTower.toAlgHom K L U) x)) y := by
    apply Admits.reflect hi hf
    rw [point_scalar]
    exact hg
  exact range_extend (d.algebra hj y he) _

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
