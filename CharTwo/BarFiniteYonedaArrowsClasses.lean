import CharTwo.BarFiniteYonedaArrowsSplice
import CharTwo.BarFiniteYonedaRationalGrading

/-!
# Unsegmented finite rational self-extension classes

Every unrestricted long sequence is equivalent to a finite rational
one. Equivalence in the unrestricted category between two finite
ones is witnessed by a pair of finite rational diagrams. In each
positive degree the quotient is in bijection with the original
finite self-extension quotient, preserving literal splice.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

variable {X X' M M' Y Y' Z : Rep G}
variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G


namespace Long

def Step (e d : Long X Y n) : Prop := e.Maps d (Arrow.id _) (Arrow.id _)

def Same (e d : Long X Y n) : Prop := Relation.EqvGen Step e d

instance setoid (X Y : Rep G) (n : ℕ) : Setoid (Long X Y n) := Relation.EqvGen.setoid Step

abbrev Classes (X Y : Rep G) (n : ℕ) := Quotient (setoid X Y n)

def project (e : Long X Y n) : Classes X Y n := Quotient.mk _ e

omit [Module.Finite K A] in
theorem project_eq {e d : Long X Y n} : e.project = d.project ↔ e.Same d :=
  ⟨Quotient.exact,fun h => Quotient.sound (a := e) (b := d) h⟩

theorem step_iff (e d : Long X Y n) : e.Step d ↔ e.toLong.Step d.toLong :=
  e.maps_iff d _ _

theorem Same.forget {e d : Long X Y n} (h : e.Same d) : e.toLong.Same d.toLong :=
  diagramMap toLong (fun e d => (e.step_iff d).mp) h

def forget : Classes X Y n → Yoneda.Long.Classes X.obj Y.obj n :=
  Quotient.lift (fun e => e.toLong.project) (fun _ _ h => Yoneda.Long.project_eq.mpr (Same.forget h))

end Long

abbrev LongSelf (G : AffineGroup K A) := Long (Rep.unit G) (Rep.unit G)

namespace Long

variable [CharP K 2]

theorem rational_target (e : Yoneda.Long (unitObj ε) (unitObj ε) n) :
    ∃ r : LongSelf G n, ∀ d, e.Same d → d.Step r.toLong := by
  obtain ⟨r,hr⟩ := e.finite_target (unit_identifies ε) (unit_finite ε)
  obtain ⟨x,hx⟩ := toFinite_surjective (X := Rep.unit G) (Y := Rep.unit G) r
  refine ⟨x,?_⟩
  rw [← hx] at hr
  exact hr

theorem common_iff (e d : LongSelf G n) :
    e.toLong.Same d.toLong ↔ ∃ r : LongSelf G n, e.Step r ∧ d.Step r := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := rational_target (G := G) e.toLong
    exact ⟨r,(e.step_iff r).mpr (hr _ (.refl _)),(d.step_iff r).mpr (hr _ h)⟩
  rintro ⟨r,he,hd⟩
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ ((e.step_iff r).mp he))
    (.symm _ _ (.rel _ _ ((d.step_iff r).mp hd)))

theorem same_iff (e d : LongSelf G n) : e.Same d ↔ e.toLong.Same d.toLong := by
  refine ⟨Same.forget,fun h => ?_⟩
  obtain ⟨r,he,hd⟩ := (common_iff e d).mp h
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ he) (.symm _ _ (.rel _ _ hd))

theorem forget_bijective :
    Function.Bijective (forget (X := Rep.unit G) (Y := Rep.unit G) (n := n)) := by
  constructor
  · intro x y h
    obtain ⟨e,rfl⟩ := Quotient.exists_rep x
    obtain ⟨d,rfl⟩ := Quotient.exists_rep y
    exact project_eq.mpr ((e.same_iff d).mpr (Yoneda.Long.project_eq.mp h))
  intro x
  obtain ⟨e,rfl⟩ := Quotient.exists_rep x
  obtain ⟨r,hr⟩ := rational_target (G := G) e
  exact ⟨r.project,Yoneda.Long.project_eq.mpr (.symm _ _ (.rel _ _ (hr _ (.refl _))))⟩

variable (G)

def allClasses (n : ℕ) :
    Classes (Rep.unit G) (Rep.unit G) n ≃ Yoneda.Long.Classes (unitObj ε) (unitObj ε) n :=
  Equiv.ofBijective (forget (X := Rep.unit G) (Y := Rep.unit G)) forget_bijective

end Long

namespace Extension

def flatten : Extension G (n+1) → LongSelf G n
  | .positive e => e.flatten

theorem flatten_surjective : Function.Surjective (flatten (G := G) (n := n)) :=
  fun e => ⟨.positive e.cut,e.flatten_cut⟩

theorem flatten_step (x y : Extension G (n+1)) : x.flatten.Step y.flatten ↔ x.Step y := by
  cases x with
  | positive e =>
    cases y with
    | positive d => exact e.flatten_maps d _ _

variable [CharP K 2]

theorem flatten_same (x y : Extension G (n+1)) : x.flatten.Same y.flatten ↔ x.Same y := by
  rw [Long.same_iff,same_iff]
  cases x with
  | positive e =>
    cases y with
    | positive d =>
      change e.flatten.toLong.Same d.flatten.toLong ↔ e.toSeq.Same d.toSeq
      rw [Seq.flatten_toLong,Seq.flatten_toLong,Yoneda.Seq.flatten_same]

def toLong : Classes G (n+1) → Long.Classes (Rep.unit G) (Rep.unit G) n :=
  Quotient.lift (fun e => e.flatten.project) (fun e d h => Long.project_eq.mpr ((e.flatten_same d).mpr h))

theorem toLong_bijective : Function.Bijective (toLong (G := G) (n := n)) := by
  constructor
  · intro x y h
    obtain ⟨e,rfl⟩ := Quotient.exists_rep x
    obtain ⟨d,rfl⟩ := Quotient.exists_rep y
    exact project_eq.mpr ((e.flatten_same d).mp (Long.project_eq.mp h))
  intro x
  obtain ⟨e,rfl⟩ := Quotient.exists_rep x
  obtain ⟨r,rfl⟩ := flatten_surjective e
  exact ⟨r.project,rfl⟩

def unsegmented (G : AffineGroup K A) (n : ℕ) :
    Classes G (n+1) ≃ Long.Classes (Rep.unit G) (Rep.unit G) n :=
  Equiv.ofBijective _ toLong_bijective

theorem unsegmented_project (x : Extension G (n+1)) :
    unsegmented G n x.project = x.flatten.project := rfl

end Extension

namespace Long
open _root_.CharTwo.Bar.Yoneda.Rational.Extension

variable [CharP K 2]

def incl (x : Classes (Rep.unit G) (Rep.unit G) n) : Graded G :=
  Graded.incl ((unsegmented G n).symm x)

theorem incl_project (e : Self G n) :
    incl e.flatten.project = Graded.incl (positive e).project :=
  congrArg Graded.incl ((unsegmented G n).symm_apply_apply (positive e).project)

theorem incl_splice (e : LongSelf G p) (d : LongSelf G q) :
    incl (e.splice d).project = incl e.project * incl d.project := by
  obtain ⟨e,rfl⟩ := Seq.flatten_surjective e
  obtain ⟨d,rfl⟩ := Seq.flatten_surjective d
  rw [← Seq.flatten_splice,incl_project,incl_project,incl_project,Graded.incl_splice]

theorem incl_grade (x : Graded G) :
    x ∈ Graded.grade G (n+1) ↔ ∃ e : LongSelf G n, incl e.project = x := by
  rw [Graded.grade_rep]
  constructor
  · rintro ⟨e,rfl⟩
    cases e with
    | positive e => exact ⟨e.flatten,incl_project e⟩
  rintro ⟨e,rfl⟩
  obtain ⟨e,rfl⟩ := Seq.flatten_surjective e
  exact ⟨positive e,(incl_project e).symm⟩

end Long

end
end CharTwo.Bar.Yoneda.Rational
