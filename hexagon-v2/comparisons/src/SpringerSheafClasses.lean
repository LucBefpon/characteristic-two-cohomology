import SpringerTensorLaw

/-!
# Isomorphism classes of affine line sheaves

The equivalence relation uses mutual inverse O-linear maps on all
opens. Global sections compare this quotient with the existing Picard
group. The product is checked against actual sheaf tensors.
-/
noncomputable section
namespace SpringerAffine
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Lines
open LineSheaf
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 130000

variable {R : Type} [CommRing R] [IsDomain R] {S T P : LineSheaf R}

def isoSetoid (R : Type) [CommRing R] [IsDomain R] : Setoid (LineSheaf R) where
  r S T := Nonempty (LineSheaf.Isomorphism S T)
  iseqv :=
    ⟨fun _ => cls_iff.mp rfl,fun h => cls_iff.mp (cls_iff.mpr h).symm,
      fun h k => cls_iff.mp ((cls_iff.mpr h).trans (cls_iff.mpr k))⟩

def SheafClasses (R : Type) [CommRing R] [IsDomain R] := Quotient (isoSetoid R)

def sheafClass (S : LineSheaf R) : SheafClasses R := Quotient.mk _ S

theorem sheafClass_iff : sheafClass S = sheafClass T ↔ Nonempty (LineSheaf.Isomorphism S T) :=
  Quotient.eq

def globalMap : SheafClasses R → Pic R :=
  Quotient.lift LineSheaf.cls (fun _ _ => cls_iff.mpr)

theorem global_bijective (R : Type) [CommRing R] [IsDomain R] :
    Function.Bijective (globalMap (R := R)) := by
  constructor
  · intro x y
    exact Quotient.inductionOn₂ x y fun _ _ h => sheafClass_iff.mpr (cls_iff.mp h)
  intro x
  obtain ⟨S,h⟩ := LineSheaf.onto x
  exact ⟨sheafClass S,h⟩

def globalEquiv (R : Type) [CommRing R] [IsDomain R] : SheafClasses R ≃ Pic R :=
  Equiv.ofBijective globalMap (global_bijective R)

instance (R : Type) [CommRing R] [IsDomain R] : CommGroup (SheafClasses R) :=
  (globalEquiv R).commGroup

def globalSections (R : Type) [CommRing R] [IsDomain R] : SheafClasses R ≃* Pic R :=
  (globalEquiv R).mulEquiv

theorem global_apply (S : LineSheaf R) : globalSections R (sheafClass S) = S.cls := rfl

theorem global_rep {M : Type} [AddCommGroup M] [Module R M] (h : Line R M)
    (e : M ≃ₗ[R] Γ S) :
    globalSections R (sheafClass S) = Lines.mk h :=
  (Lines.eq_iff _ _).mpr ⟨e.symm⟩

theorem product_iff : sheafClass P = sheafClass S * sheafClass T ↔
    ∃ Q : LineSheaf R, IsTensor S T Q ∧ Nonempty (LineSheaf.Isomorphism P Q) := by
  rw [←(globalSections R).injective.eq_iff,map_mul,global_apply,global_apply,global_apply]
  exact tensor_iff

theorem multiply (h : IsTensor S T P) : sheafClass P = sheafClass S * sheafClass T :=
  product_iff.mpr ⟨P,h,cls_iff.mp rfl⟩

theorem unit_class : sheafClass (fromIdeal (1 : Grading.FractionUnits R)).sheaf = 1 := by
  apply (globalSections R).injective
  rw [map_one,global_apply]
  exact LineSheaf.unit

theorem unique_classification {C : Type} [Group C] (L : LineSheaf R → C → Prop)
    (e : SheafClasses R ≃* C) (he : ∀ S c, e (sheafClass S) = c ↔ L S c) :
    ∃! f : SheafClasses R ≃* C, ∀ S c, f (sheafClass S) = c ↔ L S c := by
  refine ⟨e,he,?_⟩
  intro f hf
  apply MulEquiv.ext
  intro x
  exact Quotient.inductionOn x fun S => (hf S _).mpr ((he S _).mp rfl)

#print axioms globalSections
#print axioms global_rep
#print axioms product_iff
#print axioms multiply
#print axioms unit_class
#print axioms unique_classification
end SpringerAffine
