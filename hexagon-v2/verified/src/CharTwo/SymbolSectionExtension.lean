import CharTwo.VertexRelocalize
import Mathlib.RingTheory.Ideal.Maps

/-!
# Pullback of regular functions on a union of principal opens

For a map `R → B` on which the chosen defining functions generate the unit
ideal, a compatible section over the opens has a unique value in `B`.
Everything is expressed directly on the finite localization equalizer and
works for arbitrary rings, including rings with nilpotents.
-/

namespace CharTwo.Symbol.SectionPull
open Vertex.Cover
noncomputable section
set_option autoImplicit false

variable {K R B ι : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
  [Fintype ι] [DecidableEq ι]
  (r : ι → R) (f : R →ₐ[K] B) (cover : Ideal.span (Set.range (f ∘ r)) = ⊤)

/-- Each chart denominator clears a given section to a global function,
after taking a sufficiently high power. -/
theorem clear (y : sections r) (i : ι) :
    ∃ n : ℕ, ∃ b : R, y * res r (r i ^ n) = res r b := by
  let s := ({i} : Finset ι)
  have hs : s.Nonempty := Finset.singleton_nonempty _
  obtain ⟨m, a, ha⟩ := exists_num r (onOpen r hs y)
  have he : onOpen r hs (y * res r (∏ j ∈ s, r j) ^ m) = onOpen r hs (res r a) := by
    rw [map_mul, map_pow, onOpen_res, onOpen_res, ha]
  obtain ⟨n, hn⟩ := onOpen_eq r hs he
  have eq : ∏ j ∈ s, r j = r i := Finset.prod_singleton r i
  rw [eq, mul_left_comm, ← pow_add] at hn
  exact ⟨n+m, r i ^ n * a, by rw [map_pow, hn, map_mul, map_pow]⟩

include cover
omit [Fintype ι] [DecidableEq ι] in
theorem ideal_top (I : Ideal B) (h : ∀ i, ∃ n : ℕ, f (r i)^n ∈ I) : I = ⊤ := by
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [← cover]
  exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

omit [Fintype ι] [DecidableEq ι] in
theorem cancel {a b : B} (h : ∀ i, ∃ n : ℕ, a * f (r i)^n = b * f (r i)^n) :
    a = b := by
  let I := (Submodule.span B {a-b}).annihilator
  have he : I = ⊤ := by
    apply ideal_top r f cover
    intro i
    obtain ⟨n, hn⟩ := h i
    refine ⟨n, (Submodule.mem_annihilator_span_singleton _ _).mpr ?_⟩
    rw [smul_eq_mul, mul_comm, sub_mul, hn, sub_self]
  have hz := (Submodule.mem_annihilator_span_singleton (a-b) (1 : B)).mp
    (I.eq_top_iff_one.mp he)
  exact sub_eq_zero.mp ((one_smul B (a-b)).symm.trans hz)

omit [Fintype ι] in
theorem res_zero {a : R} (ha : res r a = 0) : f a = 0 := by
  apply cancel r f cover
  intro i
  obtain ⟨n, hn⟩ := (res_ker r a).mp ha i
  exact ⟨n, by rw [mul_comm, ← map_pow, ← map_mul, hn, map_zero, zero_mul]⟩

omit [Fintype ι] in
theorem res_eq {a b : R} (he : res r a = res r b) : f a = f b := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact res_zero r f cover (by rw [map_sub, he, sub_self])

omit cover in
/-- Multipliers for which the value of a section can be computed globally. -/
def multipliers (y : sections r) : Ideal B where
  carrier := {u | ∃ v : B, ∀ a b : R, y * res r a = res r b → u * f b = v * f a}
  zero_mem' := ⟨0, fun _ _ _ => by rw [zero_mul, zero_mul]⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, fun d e h => by rw [add_mul, add_mul, ha d e h, hb d e h]⟩
  smul_mem' := by
    rintro t u ⟨v, hv⟩
    exact ⟨t*v, fun a b h => by rw [smul_eq_mul, mul_assoc, hv a b h, mul_assoc]⟩

theorem exists_value (y : sections r) :
    ∃ v : B, ∀ a b : R, y * res r a = res r b → v * f a = f b := by
  have he : multipliers r f y = ⊤ := by
    apply ideal_top r f cover
    intro i
    obtain ⟨n, d, hd⟩ := clear r y i
    refine ⟨n, f d, fun a b hb => ?_⟩
    rw [← map_pow, ← map_mul, ← map_mul]
    apply res_eq r f cover
    rw [map_mul, map_mul, ← hb, ← hd, mul_left_comm, mul_assoc]
  obtain ⟨v,hv⟩ := (multipliers r f y).eq_top_iff_one.mp he
  exact ⟨v, fun a b hab => (hv a b hab).symm.trans (one_mul _)⟩

def value (cover : Ideal.span (Set.range (f ∘ r)) = ⊤) (y : sections r) : B :=
  Classical.choose (exists_value r f cover y)

theorem value_mul (y : sections r) {a b : R} (h : y * res r a = res r b) :
    value r f cover y * f a = f b := Classical.choose_spec (exists_value r f cover y) a b h

theorem value_res (a : R) : value r f cover (res r a) = f a := by
  have h := value_mul r f cover (res r a) (a := 1) (b := a) (by rw [map_one, mul_one])
  rwa [map_one, mul_one] at h

theorem value_add (y z : sections r) :
    value r f cover (y+z) = value r f cover y + value r f cover z := by
  apply cancel r f cover
  intro i
  obtain ⟨n, a, ha⟩ := clear r y i
  obtain ⟨m, b, hb⟩ := clear r z i
  have h : (y+z) * res r (r i ^ (n+m)) = res r (a * r i ^ m + b * r i ^ n) := by
    rw [pow_add, map_mul, add_mul, ← mul_assoc, ha, mul_comm (res r (r i ^ n)),
      ← mul_assoc z, hb, map_add, map_mul, map_mul]
  refine ⟨n+m, ?_⟩
  rw [← map_pow, value_mul r f cover _ h, map_add, map_mul, map_mul,
    ← value_mul r f cover y ha, ← value_mul r f cover z hb, pow_add, map_mul,
    add_mul, ← mul_assoc, mul_comm (f (r i ^ n)), ← mul_assoc]

theorem value_product (y z : sections r) :
    value r f cover (y*z) = value r f cover y * value r f cover z := by
  apply cancel r f cover
  intro i
  obtain ⟨n, a, ha⟩ := clear r y i
  obtain ⟨m, b, hb⟩ := clear r z i
  have h : y*z * res r (r i ^ (n+m)) = res r (a*b) := by
    rw [pow_add, map_mul, mul_mul_mul_comm, ha, hb, map_mul]
  refine ⟨n+m, ?_⟩
  rw [← map_pow, value_mul r f cover _ h, map_mul,
    ← value_mul r f cover y ha, ← value_mul r f cover z hb, pow_add,
    map_mul, mul_mul_mul_comm]

/-- Pullback to an affine test ring when the pulled-back defining functions
cover its spectrum. -/
def pull (cover : Ideal.span (Set.range (f ∘ r)) = ⊤) : ↥(sections r) →ₐ[K] B where
  toFun := value r f cover
  map_add' := value_add r f cover
  map_mul' := value_product r f cover
  map_one' := by rw [← map_one (res r), value_res, map_one]
  map_zero' := by rw [← map_zero (res r), value_res, map_zero]
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K R ↥(sections r)]
    exact (value_res r f cover _).trans (f.commutes k)

theorem pull_res (a : R) : pull r f cover (res r a) = f a := value_res r f cover a

theorem pull_injective (h : ∀ b : R, f b = 0 → res r b = 0) : Function.Injective (pull r f cover) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply Subtype.ext
  funext i
  obtain ⟨n, b, hb⟩ := clear r y i
  have hz : f b = 0 := by
    rw [← value_mul r f cover _ hb, show value r f cover y = 0 from hy, zero_mul]
  rw [h b hz, map_pow] at hb
  exact ((unit_singleton r i).pow n).mul_left_eq_zero.mp
    (congrArg (fun x : sections r => x.val i) hb)

/-- Agreement on the chosen global functions determines the pullback. -/
theorem unique (e : ↥(sections r) →ₐ[K] B) (he : ∀ a : R, e (res r a) = f a) :
    e = pull r f cover := by
  apply AlgHom.ext
  intro y
  apply cancel r f cover
  intro i
  obtain ⟨n, b, hb⟩ := clear r y i
  refine ⟨n, ?_⟩
  rw [← map_pow]
  change _ = value r f cover y * _
  rw [value_mul r f cover _ hb, ← he, ← map_mul, hb, he]

/-- A chartwise fraction formula determines the global value. -/
theorem pull_eq (y : sections r) (u : B)
    (h : ∀ i : ι, ∃ (n : ℕ) (a : R),
      y.val i * loc r {i} (r i) ^ n = loc r {i} a ∧ f a = u * f (r i)^n) :
    pull r f cover y = u := by
  apply cancel r f cover
  intro i
  obtain ⟨n, a, ha, ea⟩ := h i
  obtain ⟨m, b, hb⟩ := clear r y i
  have hb' : y.val i * loc r {i} (r i)^m = loc r {i} b := by
    rw [map_pow] at hb
    exact congrArg (fun x : sections r => x.val i) hb
  have hzero : loc r {i} (b * r i ^ n - a * r i ^ m) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb', mul_right_comm, sub_self]
  obtain ⟨t,ht⟩ := (zero_iff r {i} _).mp hzero
  rw [Finset.prod_singleton, mul_comm, sub_mul, sub_eq_zero] at ht
  have he := congrArg f ht
  simp only [map_mul, map_pow, ea] at he
  have ev : pull r f cover y * f (r i)^m = f b := by
    rw [← map_pow]
    exact value_mul r f cover y hb
  refine ⟨m+n+t, ?_⟩
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ev, he, ← mul_assoc,
    ← mul_assoc, mul_right_comm u]

end
end CharTwo.Symbol.SectionPull
