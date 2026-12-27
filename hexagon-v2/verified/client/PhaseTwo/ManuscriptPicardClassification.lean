import PhaseTwo.ManuscriptPicardStrong

/-!
# Classification by descent characters

The group isomorphism retains the criterion identifying the character
of each invertible module through the factors of its multiplication pairing.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {R A M L : Type} [CommRing R] [CommRing A] [CommGroup M]
    [Field L] [Algebra R L] [IsFractionRing R L] {f : R →+* A}
    {I J U V : Submodule R L} {c d : M}

namespace Grading

variable [IsDomain R] (E : Grading f M)

abbrev FractionUnits (R : Type) [CommRing R] [IsDomain R] :=
  (Submodule R (FractionRing R))ˣ

def classMap : FractionUnits R →* ClassGroup R :=
  (ClassGroup.mk (FractionRing R)).comp FractionalIdeal.unitsMulEquivSubmodule.symm.toMonoidHom

def Classifies (x : ClassGroup R) (c : M) : Prop :=
  ∃ I : FractionUnits R, classMap I = x ∧ E.Realizes I.val I.inv c

def Pure : Prop :=
  ∀ I J : Submodule R (FractionRing R), I*J = 1 → ∃ c, E.Realizes I J c

variable {E} {x y : ClassGroup R}

theorem classMap_one (I : FractionUnits R) : classMap I = 1 ↔ I.val.IsPrincipal :=
  ClassGroup.mk_eq_one_iff

theorem Classifies.mul (h : E.Classifies x c) (h' : E.Classifies y d) :
    E.Classifies (x*y) (c*d) := by
  obtain ⟨I,rfl,hi⟩ := h
  obtain ⟨J,rfl,hj⟩ := h'
  refine ⟨I*J,map_mul _ _ _,?_⟩
  change E.Realizes (I.val*J.val) (J.inv*I.inv) (c*d)
  rw [mul_comm J.inv]
  exact hi.mul hj

theorem Classifies.inv (h : E.Classifies x c) : E.Classifies x⁻¹ c⁻¹ := by
  obtain ⟨I,rfl,hi⟩ := h
  exact ⟨I⁻¹,map_inv _ _,hi.inv⟩

theorem Classifies.one_iff (h : E.Classifies x c) : x = 1 ↔ c = 1 := by
  obtain ⟨I,rfl,hi⟩ := h
  rw [classMap_one]
  exact ⟨hi.trivial I.mul_inv,by rintro rfl; exact hi.principal I.mul_inv⟩

theorem Classifies.unique (h : E.Classifies x c) (h' : E.Classifies y d) :
    x = y ↔ c = d := by
  simpa only [mul_inv_eq_one] using (h.mul h'.inv).one_iff

theorem Pure.total (h : E.Pure) (x : ClassGroup R) : ∃ c, E.Classifies x c := by
  refine ClassGroup.induction (FractionRing R) ?_ x
  intro I
  let U := FractionalIdeal.unitsMulEquivSubmodule I
  obtain ⟨c,hc⟩ := h U.val U.inv U.mul_inv
  exact ⟨c,U,rfl,hc⟩

theorem onto [Nontrivial A] (h : E.Strong c) : ∃ x, E.Classifies x c := by
  obtain ⟨I,J,he,hr⟩ := h.realize (FractionRing R)
  exact ⟨_,⟨I,J,he,(mul_comm _ _).trans he⟩,rfl,hr⟩

theorem classification [Nontrivial A] (h : E.Pure) (hs : ∀ c, E.Strong c) :
    ∃ e : ClassGroup R ≃* M, ∀ x c, e x = c ↔ E.Classifies x c := by
  choose p hp using h.total
  have hb : Function.Bijective p := by
    refine ⟨fun x y he => ((hp x).unique (hp y)).mpr he,fun c => ?_⟩
    obtain ⟨x,hx⟩ := onto (hs c)
    exact ⟨x,((hp x).unique hx).mp rfl⟩
  let e : ClassGroup R ≃* M :=
    { Equiv.ofBijective p hb with
      map_mul' := fun x y => ((hp _).unique ((hp x).mul (hp y))).mp rfl }
  refine ⟨e,fun x c => ?_⟩
  change p x = c ↔ _
  exact ⟨by rintro rfl; exact hp x,fun hx => ((hp x).unique hx).mp rfl⟩

end Grading
end PhaseTwo.ManuscriptPicard
