import PhaseTwo.ManuscriptLineRealization

/-!
# Affine Picard groups via invertible modules up to isomorphism
-/
namespace PhaseTwo.ManuscriptPicard.Lines
noncomputable section
open Grading
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

variable {R M N P L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Field L] [Algebra R L] [IsFractionRing R L]
    {I J U : Submodule R L}

structure Bundle (R : Type) [CommRing R] where
  carrier : Type
  [add : AddCommGroup carrier]
  [module : Module R carrier]
  line : Line R carrier

attribute [instance] Bundle.add Bundle.module

def equivalence (R : Type) [CommRing R] : Setoid (Bundle R) where
  r X Y := Nonempty (X.carrier ≃ₗ[R] Y.carrier)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl _ _⟩,fun h => h.map LinearEquiv.symm,
    fun h k => ⟨h.some.trans k.some⟩⟩

/-- Isomorphism classes of tensor-invertible modules. -/
def Pic (R : Type) [CommRing R] := Quotient (equivalence R)

def mk (h : Line R M) : Pic R := Quotient.mk _ ⟨M,h⟩

theorem eq_iff (h : Line R M) (k : Line R N) :
    mk h = mk k ↔ Nonempty (M ≃ₗ[R] N) := Quotient.eq

variable [IsDomain R]

def rep (X : Bundle R) : FractionUnits R := (line_iff.mp X.line).choose

def reprEquiv (X : Bundle R) : X.carrier ≃ₗ[R] (rep X).val :=
  (line_iff.mp X.line).choose_spec.some

theorem equal (X Y : Bundle R) :
    classMap (rep X) = classMap (rep Y) ↔ (equivalence R).r X Y := by
  rw [same_class]
  constructor
  · rintro ⟨e⟩
    exact ⟨(reprEquiv X).trans (e.trans (reprEquiv Y).symm)⟩
  rintro ⟨e⟩
  exact ⟨(reprEquiv X).symm.trans (e.trans (reprEquiv Y))⟩

def toClass : Pic R → ClassGroup R :=
  Quotient.lift (fun X => classMap (rep X)) fun X Y => (equal X Y).mpr

theorem value (h : Line R M) {I : FractionUnits R} (e : M ≃ₗ[R] I.val) :
    toClass (mk h) = classMap I :=
  (same_class _ _).mpr ⟨(reprEquiv ⟨M,h⟩).symm.trans e⟩

theorem bijective (R : Type) [CommRing R] [IsDomain R] : Function.Bijective (toClass (R := R)) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro X Y h
    exact Quotient.sound ((equal X Y).mp h)
  intro x
  refine ClassGroup.induction (FractionRing R) ?_ x
  intro I
  let J := FractionalIdeal.unitsMulEquivSubmodule I
  exact ⟨mk (invertible J),value _ (I := J) (LinearEquiv.refl _ _)⟩

def classEquiv (R : Type) [CommRing R] [IsDomain R] : Pic R ≃ ClassGroup R :=
  Equiv.ofBijective toClass (bijective R)

instance (R : Type) [CommRing R] [IsDomain R] : CommGroup (Pic R) := (classEquiv R).commGroup

def picClass (R : Type) [CommRing R] [IsDomain R] : Pic R ≃* ClassGroup R :=
  (classEquiv R).mulEquiv

end
end PhaseTwo.ManuscriptPicard.Lines
