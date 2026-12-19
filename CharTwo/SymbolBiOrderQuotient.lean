import CharTwo.SymbolBiOrderIntersection

/-!
# Interchanging a descending filtration with height subquotients

Only the given symbols are used. Surjectivity in the lower height allows
one to subtract a representative there when the height class vanishes.
-/

noncomputable section
namespace CharTwo.BiOrder
set_option autoImplicit false

variable {K B E : Type} [Field K] [CommRing B] [Algebra K B] [CommRing E] [Algebra K E]
  {P : ℕ → Submodule K B} {D : ℕ → Submodule K E}

structure Compatible (J : Increasing K B) (I : Increasing K E) (s : OrderSymbols P D) : Prop where
  maps : ∀ m q (x : P q), x.val ∈ J.space m → s.symbol q x ∈ I.space m
  onto : ∀ m q (y : E), y ∈ D q → y ∈ I.space m →
    ∃ x : P q, x.val ∈ J.space m ∧ s.symbol q x = y

variable {J : Increasing K B} {I : Increasing K E} {s : OrderSymbols P D}

namespace Compatible
variable (c : Compatible J I s) (m : ℤ) (q : ℕ)

def initial : J.meetAt (P q) m →ₗ[K] I.meetAt (D q) m :=
  let u : J.meetAt (P q) m →ₗ[K] P q := Submodule.inclusion inf_le_left
  ((s.symbol q).comp u).codRestrict _ fun x =>
    ⟨s.graded _ _,c.maps m q (u x) x.property.2⟩

theorem initial_val (x : J.meetAt (P q) m) :
    (c.initial m q x).val = s.symbol q ⟨x.val,x.property.1⟩ := rfl

theorem initial_surjective : Function.Surjective (c.initial m q) := by
  intro y
  obtain ⟨x,hx,he⟩ := c.onto m q y.val y.property.1 y.property.2
  exact ⟨⟨x.val,x.property,hx⟩,Subtype.ext he⟩

theorem initial_zero (x : J.meetAt (P q) m) :
    c.initial m q x = 0 ↔ x.val ∈ P (q+1) := by
  rw [Subtype.ext_iff,c.initial_val]
  exact s.kernel q _

def onClass : J.stepImage (P q) m →ₗ[K] I.stepImage (D q) m :=
  let u := (I.meetClass (D q) m).comp (c.initial m q)
  let l := (J.previousMeet (P q) m).liftQ u fun x hx => by
    change I.meetClass (D q) m (c.initial m q x) = 0
    rw [I.meetClass_zero,c.initial_val]
    exact c.maps (m-1) q _ hx.2
  l.comp (J.meetEquiv (P q) m).symm.toLinearMap

theorem onClass_apply (x : J.meetAt (P q) m) :
    c.onClass m q (J.meetClass (P q) m x) = I.meetClass (D q) m (c.initial m q x) := by
  unfold onClass
  dsimp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [J.meetEquiv_symm_class]
  rfl

theorem onClass_surjective : Function.Surjective (c.onClass m q) := by
  intro y
  obtain ⟨y,rfl⟩ := I.meetClass_surjective (D q) m y
  obtain ⟨x,rfl⟩ := c.initial_surjective m q y
  exact ⟨_,c.onClass_apply m q x⟩

theorem next_vanish (x : J.meetAt (P (q+1)) m) :
    c.onClass m q ⟨(J.meetClass (P (q+1)) m x).val,
      J.stepImage_mono m (s.down (Nat.le_succ q)) (J.meetClass _ _ x).property⟩ = 0 := by
  let y : J.meetAt (P q) m :=
    ⟨x.val,s.down (Nat.le_succ q) x.property.1,x.property.2⟩
  change c.onClass m q (J.meetClass (P q) m y) = 0
  rw [c.onClass_apply,(c.initial_zero m q y).mpr x.property.1,map_zero]

theorem onClass_zero (x : J.stepImage (P q) m) :
    c.onClass m q x = 0 ↔ x.val ∈ J.stepImage (P (q+1)) m := by
  constructor
  · obtain ⟨x,rfl⟩ := J.meetClass_surjective (P q) m x
    rw [c.onClass_apply,I.meetClass_zero]
    intro hx
    obtain ⟨y,hy,he⟩ := c.onto (m-1) q (c.initial m q x).val (c.initial m q x).property.1 hx
    let z : J.meetAt (P q) m := ⟨y.val,y.property,J.mono (show m-1 ≤ m by omega) hy⟩
    have hz : c.initial m q z = c.initial m q x := Subtype.ext he
    have hh : (x-z).val ∈ P (q+1) :=
      (c.initial_zero m q _).mp (by rw [map_sub,hz,sub_self])
    refine ⟨⟨(x-z).val,(x-z).property.2⟩,hh,?_⟩
    change (J.meetClass (P q) m (x-z)).val = _
    rw [map_sub,(J.meetClass_zero _ m z).mpr hy,sub_zero]
  · intro hx
    obtain ⟨y,hy⟩ := J.meetClass_surjective (P (q+1)) m ⟨x.val,hx⟩
    exact (congrArg (c.onClass m q) (Subtype.ext
      (congrArg (fun w : J.stepImage (P (q+1)) m => w.val) hy.symm))).trans (c.next_vanish m q y)

/-- The q-th associated graded of the order filtration of the m-th height quotient. -/
abbrev next (P : ℕ → Submodule K B) (J : Increasing K B) (m : ℤ) (q : ℕ) :=
  (J.stepImage (P (q+1)) m).comap (J.stepImage (P q) m).subtype

abbrev joint (P : ℕ → Submodule K B) (J : Increasing K B) (m : ℤ) (q : ℕ) :=
  J.stepImage (P q) m ⧸ next P J m q

def compare : joint P J m q →ₗ[K] I.stepImage (D q) m :=
  (next P J m q).liftQ (c.onClass m q) fun x hx => (c.onClass_zero m q x).mpr hx

theorem compare_mk (x : J.stepImage (P q) m) :
    c.compare m q (Submodule.Quotient.mk x) = c.onClass m q x := rfl

def equiv : joint P J m q ≃ₗ[K] I.stepImage (D q) m :=
  LinearEquiv.ofBijective (c.compare m q) (by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [c.compare_mk,c.onClass_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    · intro y
      obtain ⟨x,rfl⟩ := c.onClass_surjective m q y
      exact ⟨Submodule.Quotient.mk x,rfl⟩)

theorem equiv_class (x : J.meetAt (P q) m) :
    c.equiv m q (Submodule.Quotient.mk (J.meetClass (P q) m x)) =
      I.meetClass (D q) m (c.initial m q x) :=
  c.onClass_apply m q x

end Compatible
end CharTwo.BiOrder
