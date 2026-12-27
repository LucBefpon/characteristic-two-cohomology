import PhaseTwo.UpperFieldExtension
import PhaseTwo.FrobeniusActionStable
import PhaseTwo.FrobeniusActionComparison
import CharTwo.SymbolPairIsomorphism

/-! # The upper subgroup and the relative Frobenius action over a geometric field -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L S : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [Algebra.FiniteType K A] [CommRing S] [Algebra L S]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

/-- Criterion on a subgroup of the relative Frobenius twist defined over K.
Only the geometric image enters. Separation holds for any smooth source. -/
structure Upper (v : H.Hom G.frobeniusTwist) (F : (G.extendField L).Flag) : Prop where
  sep : (H.extendField L).separating
  image : ∀ z : (G.frobeniusTwist.extendField L).Point L,
    (∃ u : (H.extendField L).Point L, (v.scalarExtension L).point u = z) ↔
    ∃ g ∈ F.U, (G.relativeFrobenius.scalarExtension L).point g = z

structure Geometric (X : G.frobeniusTwist.AlgebraAction R) (Y : (G.extendField L).AlgebraAction S)
    (e : R →+* S) where
  scalar : Scalar.Extends K L e
  action : (G.frobeniusTwist.extendField L).AlgebraAction S
  coaction : ∀ x, action.ρ (e x) = scalar.coactionMap (Relative.Twist K A) (X.ρ x)
  points : ∀ g : (G.extendField L).Point L, ∀ x,
    action.act ((G.relativeFrobenius.scalarExtension L).point g) x = Y.act g x
  smooth : (G.extendField L).Smooth
  factors : Representation.FactorsFrobenius Y.rep

open FrobeniusAction

def geometric (s : G.Smooth) {V : (G.extendField L).frobeniusTwist.AlgebraAction S}
    (h : Scalar.Extends K L e)
    (he : ∀ x, V.ρ (e x) = change (G := G) s h (X.ρ x))
    (hy : Y.Over V (G.extendField L).relativeFrobenius (AlgHom.id L S)) :
    Geometric X Y e where
  scalar := h
  action := V.alongHom (baseIso (G := G) L s).inv
  coaction := transported s h he
  points g x := by
    rw [along_act,← baseIso_comp (G := G) L s]
    let i := baseIso (G := G) L s
    change V.act (i.inv.point (i.hom.point ((G.extendField L).relativeFrobenius.point g))) x = _
    rw [i.inv_point,← along_act]
    exact congrArg (specialize S g) (AlgebraAction.over_id_iff.mp hy x)
  smooth := s.extendField L
  factors := (Y.frobenius_factor_iff (s.extendField L)).mpr
    ⟨V,hy,fun _ hw => factor_unique (s.extendField L) hw hy⟩

variable [IsAlgClosed L] (p : Geometric X Y e) (u : Upper v F)

abbrev Geometric.ordinary (p : Geometric X Y e) := Y.untwist p.smooth p.factors

include u in
theorem upper_geometric (x : S) :
    Untwist.of L S x ∈ p.ordinary.upperFixed F ↔
    x ∈ (v.scalarExtension L).invariants p.action := by
  rw [invariants_points u.sep,AlgebraAction.mem_upperFixed]
  have hf (g : (G.extendField L).Point L) :
      p.ordinary.act g (Untwist.of L S x) = Untwist.of L S x ↔
      p.action.act ((G.relativeFrobenius.scalarExtension L).point g) x = x := by
    rw [p.points,Y.untwist_act,Untwist.val_of,(Untwist.of L S).injective.eq_iff]
  constructor
  · intro hx t
    obtain ⟨g,hg,he⟩ := (u.image _).mp ⟨t,rfl⟩
    rw [← he]
    exact (hf g).mp (hx g hg)
  intro hx g hg
  obtain ⟨t,he⟩ := (u.image _).mpr ⟨g,hg,rfl⟩
  rw [hf,← he]
  exact hx t

end PhaseTwo.UpperField
