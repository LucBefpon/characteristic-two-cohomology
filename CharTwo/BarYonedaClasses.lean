import CharTwo.BarYonedaCochains

/-!
# Self-extensions and the full sequence-equivalence relation

Degree zero is the space of endomorphisms of the trivial module. In
positive degree we take actual strings of short exact sequences with
fixed trivial endpoints. The relation and its quotient are defined
before choosing comparison diagrams or passing to cohomology.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

inductive Extension : ℕ → Type 1 where
  | zero (a : End ε) : Extension 0
  | positive {n : ℕ} (e : Self ε n) : Extension (n+1)

namespace Extension
variable {ε} {n : ℕ}

def Same : {n : ℕ} → Extension ε n → Extension ε n → Prop
  | _,.zero a,.zero b => a = b
  | _,.positive e,.positive d => e.Same d

theorem same_refl (x : Extension ε n) : x.Same x := by
  cases x with
  | zero a => exact Eq.refl a
  | positive e => exact Relation.EqvGen.refl e

theorem Same.symm {x y : Extension ε n} (h : x.Same y) : y.Same x := by
  cases x <;> cases y
  · exact Eq.symm h
  · exact Relation.EqvGen.symm _ _ h

theorem Same.trans {x y z : Extension ε n} (h : x.Same y) (k : y.Same z) : x.Same z := by
  cases x <;> cases y <;> cases z
  · exact Eq.trans h k
  · exact Relation.EqvGen.trans _ _ _ h k

instance setoid (ε : A →ₐ[K] K) (n : ℕ) : Setoid (Extension ε n) where
  r := Same
  iseqv := ⟨same_refl,Same.symm,Same.trans⟩

abbrev Classes (ε : A →ₐ[K] K) (n : ℕ) := Quotient (setoid ε n)

def project (x : Extension ε n) : Classes ε n := Quotient.mk _ x

theorem project_eq {x y : Extension ε n} : x.project = y.project ↔ x.Same y :=
  ⟨Quotient.exact,fun h => Quotient.sound (a := x) (b := y) h⟩

variable [Module.Finite K A]

def Checks : {n : ℕ} → Extension ε n → Cycle ε → Prop
  | _,.zero a,z => (unitMap ε).comp a = into ε z
  | _,.positive e,z => e.Rep ε 0 (unitMap ε) (into ε z)

variable [CharP K 2] {x y : Extension ε n} {z w : Cycle ε}

theorem Checks.degree (h : x.Checks z) : z.val ∈ piece K (V ε) n := by
  apply (homEquiv_degree ε).mpr
  change At ε n (into ε z)
  cases x with
  | zero a =>
    rw [← show (unitMap ε).comp a = into ε z from h]
    exact fun c => (unit_identifies ε).atTerm (a c)
  | @positive n e =>
    have hr := (show e.Rep ε 0 (unitMap ε) (into ε z) from h).right
    rw [Nat.zero_add] at hr
    exact hr.atTerm

theorem checks_some (x : Extension ε n) : ∃ z, x.Checks z := by
  cases x with
  | zero a =>
    have hi := unit_identifies ε
    have h : Cocycle ε 0 ((unitMap ε).comp a) :=
      ⟨fun x => hi.atTerm (a x),fun x => hi.closed (a x)⟩
    obtain ⟨z,_,hz⟩ := of_cocycle ε h
    exact ⟨z,hz.symm⟩
  | positive e =>
    obtain ⟨v,h⟩ := e.represents (unit_identifies ε).toCocycle
    obtain ⟨z,_,rfl⟩ := of_cocycle ε h.right
    exact ⟨z,h⟩

theorem realize (hz : z.val ∈ piece K (V ε) n) : ∃ x : Extension ε n, x.Checks z := by
  have h := into_cocycle ε hz
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := (unit_identifies ε).factor h
    exact ⟨.zero a,ha⟩
  | succ n =>
    obtain ⟨e,he,_⟩ := Seq.realize n (unit_identifies ε)
      (show Cocycle ε (0+n+1) (into ε z) by rwa [Nat.zero_add])
    exact ⟨.positive e,he⟩

theorem Checks.same_iff (h : x.Checks z) (k : y.Checks w) :
    x.Same y ↔ cls K (V ε) z = cls K (V ε) w := by
  cases x with
  | positive e => cases y with | positive d => exact self_compare ε h k
  | zero a =>
    cases y with
    | zero b =>
      have hz := h.degree
      have hw := k.degree
      change (unitMap ε).comp a = into ε z at h
      change (unitMap ε).comp b = into ε w at k
      change a = b ↔ _
      constructor
      · rintro rfl
        exact congrArg (cls K (V ε)) (Subtype.ext ((homEquiv ε).injective (h.symm.trans k)))
      · intro he
        obtain ⟨f,hf⟩ := cls_eq_iff.mp he
        have ht : z.val = w.val := by
          apply sub_eq_zero.mp
          have hh := part_zero_d f
          rwa [hf,map_sub,part_same hz,part_same hw] at hh
        have hzw : z = w := Subtype.ext ht
        rw [hzw] at h
        exact LinearMap.ext fun c => (unit_identifies ε).inj (LinearMap.congr_fun (h.trans k.symm) c)

/-- The class of the final map in any comparison diagram. -/
def value (x : Extension ε n) : augmented ε := cls K (V ε) (checks_some x).choose

theorem Checks.value_eq (h : x.Checks z) : x.value = cls K (V ε) z :=
  ((checks_some x).choose_spec.same_iff h).mp x.same_refl

theorem value_degree (x : Extension ε n) : x.value ∈ degree K (V ε) n :=
  mem_degree.mpr ⟨_,(checks_some x).choose_spec.degree,rfl⟩

theorem same_iff_value : x.Same y ↔ x.value = y.value :=
  (checks_some x).choose_spec.same_iff (checks_some y).choose_spec

theorem value_surjective {a : augmented ε} (ha : a ∈ degree K (V ε) n) :
    ∃ x : Extension ε n, x.value = a := by
  obtain ⟨z,hz,rfl⟩ := mem_degree.mp ha
  obtain ⟨x,hx⟩ := realize hz
  exact ⟨x,hx.value_eq⟩

def toBar (ε : A →ₐ[K] K) (n : ℕ) : Classes ε n → Hd ε n :=
  Quotient.lift (fun x => ⟨x.value,x.value_degree⟩)
    (fun _ _ h => Subtype.ext (same_iff_value.mp h))

theorem toBar_project (x : Extension ε n) : (toBar ε n x.project).val = x.value := rfl

theorem toBar_bijective (ε : A →ₐ[K] K) (n : ℕ) : Function.Bijective (toBar ε n) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨y,rfl⟩ := Quotient.exists_rep y
    exact project_eq.mpr (same_iff_value.mpr (congrArg Subtype.val h))
  · intro a
    obtain ⟨x,hx⟩ := value_surjective a.property
    exact ⟨x.project,Subtype.ext hx⟩

def equiv (ε : A →ₐ[K] K) (n : ℕ) : Classes ε n ≃ Hd ε n :=
  Equiv.ofBijective _ (toBar_bijective ε n)

theorem equiv_project (x : Extension ε n) : (equiv ε n x.project).val = x.value := rfl

end Extension
end
end CharTwo.Bar.Yoneda
