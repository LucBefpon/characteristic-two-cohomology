import CharTwo.BarFiniteYonedaRealization

/-!
# Quotient by finite Yoneda diagrams

Both vertices of each generating diagram lie in the finite subcategory.
Consequently all intermediate sequences of the generated relation do too.
The forgetful map on this quotient is a bijection in every degree.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

/-- Positive extensions with all middle modules finite. The degree is
one more than the index, as for `Self`. -/
abbrev FiniteSelf (ε : A →ₐ[K] K) (n : ℕ) := {e : Self ε n // e.FiniteTerms}

@[ext] structure FiniteExtension (ε : A →ₐ[K] K) (n : ℕ) where
  val : Extension ε n
  terms : val.FiniteTerms

namespace FiniteExtension

def zero (a : End ε) : FiniteExtension ε 0 := ⟨.zero a,True.intro⟩

def positive (e : FiniteSelf ε n) : FiniteExtension ε (n+1) := ⟨.positive e.val,e.property⟩

def Step (x y : FiniteExtension ε n) : Prop := x.val.Diagram y.val

def Same (x y : FiniteExtension ε n) : Prop := Relation.EqvGen Step x y

instance setoid (ε : A →ₐ[K] K) (n : ℕ) : Setoid (FiniteExtension ε n) :=
  Relation.EqvGen.setoid Step

abbrev Classes (ε : A →ₐ[K] K) (n : ℕ) := Quotient (setoid ε n)

def project (x : FiniteExtension ε n) : Classes ε n := Quotient.mk _ x

variable {x y : FiniteExtension ε n}

theorem project_eq : x.project = y.project ↔ x.Same y :=
  ⟨Quotient.exact,fun h => Quotient.sound (a := x) (b := y) h⟩

theorem Same.forget (h : x.Same y) : x.val.Same y.val := by
  induction h with
  | refl => exact Extension.same_refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel _ _ h => exact Extension.Diagram.same h

def forget (x : Classes ε n) : Extension.Classes ε n :=
  Quotient.lift (fun z : FiniteExtension ε n => z.val.project)
    (fun _ _ h => Extension.project_eq.mpr (Same.forget h)) x

theorem forget_project (x : FiniteExtension ε n) : forget x.project = x.val.project := rfl

variable [CharP K 2] [Module.Finite K A]

/-- A two-arrow diagram through one finite object suffices, even for
equivalence originally witnessed by an arbitrary unrestricted zigzag. -/
theorem same_iff : x.Same y ↔ x.val.Same y.val := by
  refine ⟨Same.forget,fun h => ?_⟩
  obtain ⟨r,hr,hx,hy⟩ := (x.val.same_iff_finite_target y.val).mp h
  exact Relation.EqvGen.trans x ⟨r,hr⟩ y (.rel _ _ hx) (.symm _ _ (.rel _ _ hy))

theorem common_iff : x.Same y ↔ ∃ r : FiniteExtension ε n, x.Step r ∧ y.Step r := by
  rw [same_iff,Extension.same_iff_finite_target]
  exact ⟨fun ⟨r,hr,hx,hy⟩ => ⟨⟨r,hr⟩,hx,hy⟩,fun ⟨r,hx,hy⟩ => ⟨r.val,r.terms,hx,hy⟩⟩

theorem forget_bijective (ε : A →ₐ[K] K) (n : ℕ) :
    Function.Bijective (forget (ε := ε) (n := n)) := by
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep b
    exact project_eq.mpr (same_iff.mpr (Extension.project_eq.mp h))
  intro a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨r,hr,univ⟩ := x.finite_target
  exact ⟨(mk r hr).project,Extension.project_eq.mpr (univ x x.same_refl).same.symm⟩

def equivalence (ε : A →ₐ[K] K) (n : ℕ) : Classes ε n ≃ Extension.Classes ε n :=
  Equiv.ofBijective _ (forget_bijective ε n)

theorem equivalence_project (x : FiniteExtension ε n) :
    equivalence ε n x.project = x.val.project := rfl

def bar (ε : A →ₐ[K] K) (n : ℕ) : Classes ε n ≃ Hd ε n :=
  (equivalence ε n).trans (Extension.equiv ε n)

theorem bar_project (x : FiniteExtension ε n) : (bar ε n x.project).val = x.val.value := rfl

theorem classification {z w : Cycle ε} (hx : x.val.Checks z) (hy : y.val.Checks w) :
    x.project = y.project ↔ cls K (V ε) z = cls K (V ε) w :=
  project_eq.trans (same_iff.trans (hx.same_iff hy))

theorem realize {z : Cycle ε} (hz : z.val ∈ piece K (V ε) n) :
    ∃ x : FiniteExtension ε n, x.val.Checks z := by
  obtain ⟨x,hx,h⟩ := Extension.finite_realize hz
  exact ⟨⟨x,hx⟩,h⟩

theorem surjective {a : augmented ε} (ha : a ∈ degree K (V ε) n) :
    ∃ x : FiniteExtension ε n, x.val.value = a := by
  obtain ⟨z,hz,rfl⟩ := mem_degree.mp ha
  obtain ⟨x,hx⟩ := realize hz
  exact ⟨x,hx.value_eq⟩

end FiniteExtension

end
end CharTwo.Bar.Yoneda
