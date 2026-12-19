import CharTwo.BarFiniteYonedaTerms

/-!
# A finite comparison target for an entire extension class

Pull back the final term of a truncated injective resolution along a
cocycle. At earlier stages pull back along the inclusion of the next
kernel. Every extension representing the same class has a morphism to
this one, even if the given extension has infinite-dimensional terms.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

namespace Seq
variable [Module.Finite K A] [CharP K 2] {u : ToI ε X} {v : ToI ε Y}

theorem finite_realize (n : ℕ) (hx : Identifies ε p u) (hy : Y.Finite)
    (hv : Cocycle ε (p+n+1) v) :
    ∃ r : Seq X Y n, r.FiniteTerms ∧ r.Rep ε p u v ∧ ∀ {U W : Obj A}
      (d : Seq U W n) (a : Hom U X) (b : Hom W Y),
        d.Rep ε p (u.comp a) (v.comp b) → d.Maps r a b := by
  induction n generalizing X p with
  | zero =>
    let s := pullSequence hx hv
    refine ⟨.one s,s.finite_of_ends hx.finite hy,.one (pull_rep hx hv),?_⟩
    rintro U W d a b hd
    cases hd with
    | one h => exact .one (pull_maps hx hv a b h)
  | succ n ih =>
    have j := inc_identifies ε (p+1)
    rw [show p+(n+1) = p+1+n by omega] at hv
    obtain ⟨r,hr,hv',univ⟩ := ih j hv
    let s := pullSequence hx j.toCocycle
    refine ⟨.cons s r,⟨s.finite_of_ends hx.finite j.finite,hr⟩,
      .cons (pull_rep hx j.toCocycle) hv',?_⟩
    rintro U W d a b hd
    cases hd with
    | cons l t =>
      obtain ⟨g,hg⟩ := j.factor l.right
      exact .cons (pull_maps hx j.toCocycle a g (by rwa [hg])) (univ _ g b (by rwa [hg]))

theorem finite_target (e : Seq X Y n) (hx : Identifies ε p u) (hy : Y.Finite) :
    ∃ r : Seq X Y n, r.FiniteTerms ∧ ∀ d, e.Same d → d.Step r := by
  obtain ⟨v,hv⟩ := e.represents hx.toCocycle
  obtain ⟨r,hr,_,hu⟩ := finite_realize n hx hy hv.right
  exact ⟨r,hr,fun d hd => hu d LinearMap.id LinearMap.id ((same_rep hd hx.toCocycle).mp hv)⟩

end Seq

namespace Extension

/-- A single diagram, with the identity on both copies of the ground
field. In degree zero the two endomorphisms must coincide. -/
def Diagram : {n : ℕ} → Extension ε n → Extension ε n → Prop
  | _,.zero a,.zero b => a = b
  | _,.positive e,.positive d => e.Step d

theorem Diagram.same {x y : Extension ε n} (h : x.Diagram y) : x.Same y := by
  cases x <;> cases y
  · exact h
  · exact Relation.EqvGen.rel _ _ h

variable [Module.Finite K A] [CharP K 2]

theorem finite_target (x : Extension ε n) :
    ∃ r : Extension ε n, r.FiniteTerms ∧ ∀ y, x.Same y → y.Diagram r := by
  cases x with
  | zero a =>
    refine ⟨.zero a,True.intro,?_⟩
    rintro (_|_) h
    exact Eq.symm h
  | positive e =>
    obtain ⟨r,hr,univ⟩ := e.finite_target (unit_identifies ε) (unit_finite ε)
    refine ⟨.positive r,hr,?_⟩
    intro y h
    cases y with
    | positive d => exact univ d h

theorem same_iff_finite_target (x y : Extension ε n) :
    x.Same y ↔ ∃ r : Extension ε n, r.FiniteTerms ∧ x.Diagram r ∧ y.Diagram r := by
  constructor
  · intro h
    obtain ⟨r,hr,univ⟩ := x.finite_target
    exact ⟨r,hr,univ x x.same_refl,univ y h⟩
  rintro ⟨r,_,hx,hy⟩
  exact hx.same.trans hy.same.symm

theorem finite_realize {z : Cycle ε} (hz : z.val ∈ piece K (V ε) n) :
    ∃ x : Extension ε n, x.FiniteTerms ∧ x.Checks z := by
  have h := into_cocycle ε hz
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := (unit_identifies ε).factor h
    exact ⟨.zero a,True.intro,ha⟩
  | succ n =>
    obtain ⟨e,hf,he,_⟩ := Seq.finite_realize n (unit_identifies ε) (unit_finite ε)
      (show Cocycle ε (0+n+1) (into ε z) by rwa [Nat.zero_add])
    exact ⟨.positive e,hf,he⟩

end Extension

end
end CharTwo.Bar.Yoneda
