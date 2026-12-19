import CharTwo.BarFiniteYonedaRows

/-!
# Classification by finite rational zigzags

These representatives and diagrams use vector-space exactness and
comodule intertwiners. A single common finite rational target suffices
for any two equal classes. All classes of arbitrary-dimensional module
extensions admit such representatives.
-/

namespace CharTwo.Bar.Yoneda.Rational
open Resolution FiniteGroup AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {p q n : ℕ}

inductive Extension (G : AffineGroup K A) [Module.Finite K A] : ℕ → Type 1 where
  | zero (a : Arrow (Rep.unit G) (Rep.unit G)) : Extension G 0
  | positive {n : ℕ} (e : Seq (Rep.unit G) (Rep.unit G) n) : Extension G (n+1)

namespace Extension
variable [Module.Finite K A]
attribute [local instance] FiniteGroup.dualFinite
local notation "ε" => Dual.augmentation G


def Step : {n : ℕ} → Extension G n → Extension G n → Prop
  | _,.zero a,.zero b => a = b
  | _,.positive e,.positive d => e.Maps d (Arrow.id _) (Arrow.id _)

def Same (x y : Extension G n) : Prop := Relation.EqvGen Step x y

instance setoid (G : AffineGroup K A) (n : ℕ) : Setoid (Extension G n) :=
  Relation.EqvGen.setoid Step

abbrev Classes (G : AffineGroup K A) (n : ℕ) := Quotient (setoid G n)

def project (x : Extension G n) : Classes G n := Quotient.mk _ x

theorem project_eq {x y : Extension G n} : x.project = y.project ↔ x.Same y :=
  ⟨Quotient.exact,fun h => Quotient.sound (a := x) (b := y) h⟩

def toFinite : {n : ℕ} → Extension G n → FiniteExtension ε n
  | _,.zero a => .zero a.linear
  | _,.positive e => .positive ⟨e.toSeq,e.finite⟩

abbrev toAll (x : Extension G n) : Yoneda.Extension ε n := x.toFinite.val

theorem toFinite_surjective : Function.Surjective (toFinite (G := G) (n := n)) := by
  rintro ⟨x,hx⟩
  cases x with
  | zero a => exact ⟨.zero (Arrow.ofLinear a),rfl⟩
  | positive e =>
    obtain ⟨d,hd⟩ := Seq.realize (X := Rep.unit G) (Y := Rep.unit G) e hx
    exact ⟨.positive d,FiniteExtension.ext (congrArg Yoneda.Extension.positive hd)⟩

def ofFinite (x : FiniteExtension ε n) : Extension G n := (toFinite_surjective x).choose

theorem toFinite_ofFinite (x : FiniteExtension ε n) : (ofFinite x).toFinite = x :=
  (toFinite_surjective x).choose_spec

theorem step_iff (x y : Extension G n) : x.Step y ↔ x.toFinite.Step y.toFinite := by
  cases x with
  | zero a =>
    cases y with
    | zero b => exact ⟨fun h => congrArg Arrow.linear h,fun h => (Arrow.equiv _ _).injective h⟩
  | positive e =>
    cases y with
    | positive d => exact e.maps_iff d _ _

theorem Same.forget {x y : Extension G n} (h : x.Same y) : x.toFinite.Same y.toFinite := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact Relation.EqvGen.trans _ _ _ ih ik
  | rel e d h => exact Relation.EqvGen.rel _ _ ((step_iff e d).mp h)

def forget : Classes G n → FiniteExtension.Classes ε n :=
  Quotient.lift (fun x => x.toFinite.project) (fun _ _ h => FiniteExtension.project_eq.mpr (Same.forget h))

theorem forget_project (x : Extension G n) : forget x.project = x.toFinite.project := rfl

variable [CharP K 2]

/-- Every comparison in the finite-module presentation is expressible
by equivariant vector-space maps between these rational sequences. -/
theorem common_iff (x y : Extension G n) :
    x.toAll.Same y.toAll ↔ ∃ r : Extension G n, x.Step r ∧ y.Step r := by
  rw [toAll,toAll,← FiniteExtension.same_iff,FiniteExtension.common_iff]
  constructor
  · rintro ⟨z,hx,hy⟩
    obtain ⟨r,rfl⟩ := toFinite_surjective z
    exact ⟨r,(step_iff _ _).mpr hx,(step_iff _ _).mpr hy⟩
  rintro ⟨r,hx,hy⟩
  exact ⟨r.toFinite,(step_iff _ _).mp hx,(step_iff _ _).mp hy⟩

theorem same_iff (x y : Extension G n) : x.Same y ↔ x.toAll.Same y.toAll := by
  refine ⟨fun h => h.forget.forget,fun h => ?_⟩
  obtain ⟨r,hx,hy⟩ := (common_iff x y).mp h
  exact Relation.EqvGen.trans x r y (.rel _ _ hx) (.symm _ _ (.rel _ _ hy))

theorem rational_target (x : Yoneda.Extension ε n) :
    ∃ r : Extension G n, ∀ y : Yoneda.Extension ε n, x.Same y → y.Diagram r.toAll := by
  obtain ⟨z,hz,univ⟩ := x.finite_target
  obtain ⟨r,hr⟩ := toFinite_surjective (G := G) ⟨z,hz⟩
  exact ⟨r,by rw [toAll,hr]; exact univ⟩

theorem forget_bijective : Function.Bijective (forget (G := G) (n := n)) := by
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    exact project_eq.mpr ((same_iff x y).mpr (FiniteExtension.Same.forget (FiniteExtension.project_eq.mp h)))
  intro a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := toFinite_surjective x
  exact ⟨y.project,rfl⟩

variable (G)

def equivalence (n : ℕ) : Classes G n ≃ FiniteExtension.Classes ε n :=
  Equiv.ofBijective _ forget_bijective

def allClasses (n : ℕ) : Classes G n ≃ Yoneda.Extension.Classes ε n :=
  (equivalence G n).trans (FiniteExtension.equivalence ε n)

def bar (n : ℕ) : Classes G n ≃ Hd ε n :=
  (equivalence G n).trans (FiniteExtension.bar ε n)

variable {G}

theorem allClasses_project (x : Extension G n) : allClasses G n x.project = x.toAll.project := rfl

theorem bar_project (x : Extension G n) : (bar G n x.project).val = x.toAll.value := rfl

theorem classification {x y : Extension G n} {z w : Cycle ε} (hx : x.toAll.Checks z)
    (hy : y.toAll.Checks w) :
    x.project = y.project ↔ cls K (Resolution.V ε) z = cls K (Resolution.V ε) w :=
  project_eq.trans ((same_iff x y).trans (hx.same_iff hy))

theorem realize {z : Cycle ε} (hz : z.val ∈ piece K (Resolution.V ε) n) :
    ∃ x : Extension G n, x.toAll.Checks z := by
  obtain ⟨x,hx⟩ := FiniteExtension.realize hz
  obtain ⟨y,rfl⟩ := toFinite_surjective x
  exact ⟨y,hx⟩

end Extension

end
end CharTwo.Bar.Yoneda.Rational
