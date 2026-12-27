import TargetBridgeSpace

/-! Local fractions in ordinary prime localizations, allowing zero divisors
in the affine ring. We use the identity and open inclusions for p. -/
namespace TargetBridge.Fractions
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000

variable {Y R : Type} [TopologicalSpace Y] [CommRing R] (p : Y → PrimeSpectrum R)
    {U V : Opens Y}

abbrev Local (x : Y) := Localization.AtPrime (p x).asIdeal

abbrev inc (x : Y) := algebraMap R (Local p x)

def Regular (s : ∀ x : U, Local p x.val) : Prop :=
  ∀ x : U, ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ U) (a b : R),
    ∀ y : W, b ∉ (p y.val).asIdeal ∧
      s (Opens.inclusion i y) * inc p y.val b = inc p y.val a

theorem regular_coord (a : R) : Regular p (U := U) (fun x => inc p x.val a) := by
  intro x
  exact ⟨U, x.property, le_rfl, a, 1, fun y => ⟨(p y.val).isPrime.one_notMem,
    by rw [map_one, mul_one]⟩⟩

theorem regular_res (i : V ≤ U) {s : ∀ x : U, Local p x.val} (h : Regular p s) :
    Regular p (U := V) (fun y => s (Opens.inclusion i y)) := by
  intro x
  obtain ⟨W, m, j, a, b, e⟩ := h (Opens.inclusion i x)
  exact ⟨V ⊓ W, ⟨x.property, m⟩, inf_le_left, a, b, fun y => e ⟨y.val, y.property.2⟩⟩

theorem regular_add {s t : ∀ x : U, Local p x.val} (hs : Regular p s) (ht : Regular p t) :
    Regular p (s + t) := by
  intro x
  obtain ⟨V, m, i, a, b, h⟩ := hs x
  obtain ⟨W, n, j, c, d, k⟩ := ht x
  refine ⟨V ⊓ W, ⟨m, n⟩, inf_le_left.trans i, a*d+c*b, b*d, fun y => ?_⟩
  obtain ⟨hb, he⟩ := h ⟨y.val, y.property.1⟩
  obtain ⟨hd, ke⟩ := k ⟨y.val, y.property.2⟩
  refine ⟨(p y.val).isPrime.mul_notMem hb hd, ?_⟩
  let z : U := ⟨y.val, i y.property.1⟩
  let f := inc p y.val
  change s z * f b = f a at he
  change t z * f d = f c at ke
  change (s z + t z) * f (b*d) = f (a*d+c*b)
  rw [map_mul, add_mul, ← mul_assoc, he, mul_comm (f b) (f d), ← mul_assoc, ke,
    map_add, map_mul, map_mul]

theorem regular_mul {s t : ∀ x : U, Local p x.val} (hs : Regular p s) (ht : Regular p t) :
    Regular p (s * t) := by
  intro x
  obtain ⟨V, m, i, a, b, h⟩ := hs x
  obtain ⟨W, n, j, c, d, k⟩ := ht x
  refine ⟨V ⊓ W, ⟨m, n⟩, inf_le_left.trans i, a*c, b*d, fun y => ?_⟩
  obtain ⟨hb, he⟩ := h ⟨y.val, y.property.1⟩
  obtain ⟨hd, ke⟩ := k ⟨y.val, y.property.2⟩
  refine ⟨(p y.val).isPrime.mul_notMem hb hd, ?_⟩
  let z : U := ⟨y.val, i y.property.1⟩
  let f := inc p y.val
  change s z * f b = f a at he
  change t z * f d = f c at ke
  change s z * t z * f (b*d) = f (a*c)
  rw [map_mul, mul_mul_mul_comm, he, ke, map_mul]

variable (K : Type) [Field K] [Algebra K R]

def ring (U : Opens Y) : Subalgebra K (∀ x : U, Local p x.val) where
  carrier := {s | Regular p s}
  add_mem' := regular_add p
  mul_mem' := regular_mul p
  algebraMap_mem' k := by
    have h : algebraMap K (∀ x : U, Local p x.val) k =
        fun x : U => inc p x.val (algebraMap K R k) := by
      funext x
      exact IsScalarTower.algebraMap_apply K R (Local p x.val) k
    rw [h]
    exact regular_coord _ _

abbrev Sec (U : Opens Y) := ↥(ring p K U)

def res (i : V ≤ U) : Sec p K U →ₐ[K] Sec p K V where
  toFun s := ⟨fun y => s.val (Opens.inclusion i y), regular_res p i s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def coord (U : Opens Y) : R →ₐ[K] Sec p K U where
  toFun a := ⟨fun x => inc p x.val a, regular_coord p a⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  commutes' k := Subtype.ext (funext fun x => (IsScalarTower.algebraMap_apply K R (Local p x.val) k).symm)

def value {x : Y} (h : x ∈ U) : Sec p K U →ₐ[K] Local p x where
  toFun s := s.val ⟨x,h⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

#print axioms ring
#print axioms coord

end
end TargetBridge.Fractions
