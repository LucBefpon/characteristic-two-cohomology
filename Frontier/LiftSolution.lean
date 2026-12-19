import Frontier.LiftDimension

/-! # A quotient of the ring of permanent symbols -/
namespace Frontier.Lift
set_option autoImplicit false

section
variable {R A C D : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing D]

theorem descend (u : R →+* A) (v : R →+* C) (h : D →+* A)
    (hk : ∀ x, u x = 0 → v x = 0) (hs : ∀ z, ∃ r, u r = h z) :
    ∃ f : D →+* C, ∀ z r, u r = h z → f z = v r := by
  have agree : ∀ x y, u x = u y → v x = v y := by
    intro x y he
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hk _ (by rw [map_sub,he,sub_self])
  let b : D → R := fun z => (hs z).choose
  have hb : ∀ z, u (b z) = h z := fun z => (hs z).choose_spec
  let f : D →+* C :=
    { toFun := fun z => v (b z)
      map_zero' := (agree (b 0) 0 (by rw [hb,map_zero,map_zero])).trans (map_zero v)
      map_one' := (agree (b 1) 1 (by rw [hb,map_one,map_one])).trans (map_one v)
      map_add' := fun a b' => by
        change v (b (a+b')) = v (b a) + v (b b')
        rw [← map_add]
        apply agree
        rw [hb,map_add,map_add,hb,hb]
      map_mul' := fun a b' => by
        change v (b (a*b')) = v (b a) * v (b b')
        rw [← map_mul]
        apply agree
        rw [hb,map_mul,map_mul,hb,hb] }
  exact ⟨f,fun z r hr => agree _ _ ((hb z).trans hr.symm)⟩

/-- The exponent only has to be positive and additive as a power map.
The characteristic-two consequence uses exactly q = 2. -/
theorem rigidity [IsDomain A] (u : R →+* A) (v : R →+* C) (d q : ℕ)
    (hq : 0 < q) (add : ∀ x y : A, (x+y)^q = x^q + y^q) (hv : Function.Surjective v)
    (hk : ∀ r, u r = 0 → v r = 0) (hs : ∀ x : A, ∃ r, u r = x ^ q)
    (ha : ringKrullDim A < ↑(d+1)) (hc : ↑d ≤ ringKrullDim C) :
    (∀ r, u r = 0 ↔ v r = 0) ∧
    (∃ s : C →+* A, Function.Injective s ∧
       (∀ r, s (v r) = u r) ∧ (∀ a, ∃ c, s c = a ^ q)) ∧ IsDomain C := by
  let power : A →+* A :=
    { toFun := fun x => x ^ q
      map_zero' := zero_pow hq.ne'
      map_one' := one_pow q
      map_add' := add
      map_mul' := fun x y => mul_pow x y q }
  obtain ⟨f,hf⟩ := descend u v power hk hs
  have hw : ∀ r, f (u r) = v r ^ q := by
    intro r
    rw [← map_pow]
    exact hf _ _ (map_pow u r q)
  have pf : ∀ c : C, ∃ (y : A) (n : ℕ), 0 < n ∧ f y = c ^ n := by
    intro c
    obtain ⟨r,rfl⟩ := hv c
    exact ⟨u r,q,hq,hw r⟩
  have inj := dimension A C f d pf ha hc
  have back : ∀ r, v r = 0 → u r = 0 := by
    intro r h
    apply inj
    rw [hw,h,zero_pow hq.ne',map_zero]
  obtain ⟨s,hs'⟩ := descend v u (RingHom.id C) back hv
  have comp : ∀ r, s (v r) = u r := fun r => hs' _ r rfl
  have mono : Function.Injective s := by
    intro c e he
    obtain ⟨x,rfl⟩ := hv c
    obtain ⟨y,rfl⟩ := hv e
    rw [comp,comp] at he
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hk _ (by rw [map_sub,he,sub_self])
  refine ⟨fun r => ⟨hk r,back r⟩,⟨s,mono,comp,?_⟩,Function.Injective.isDomain s mono⟩
  intro a
  obtain ⟨r,hr⟩ := hs a
  exact ⟨v r,(comp r).trans hr⟩

end

theorem comparison : comparisonStatement := by
  intro R A C _ _ _ _ _ u v d
  exact rigidity u v d 2 (by decide) CharTwo.add_sq

end Frontier.Lift
