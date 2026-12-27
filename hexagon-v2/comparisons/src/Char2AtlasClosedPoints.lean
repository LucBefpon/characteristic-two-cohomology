import Char2AtlasPointTest

/-!
Recover the generic pullback by testing the action only on closed points
of the common open. A specialized chart denominator may vanish identically.
-/
namespace Char2Atlas.Product
open TopologicalSpace CharTwo CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E R Y A : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [TopologicalSpace Y] [PreirreducibleSpace Y]
    {L : Y → Subalgebra K E} {O : Opens Y} {T : Subalgebra K E}
    (o : Identification L (Base.rings K R E) O) (ho : (O : Set Y).Nonempty)
    [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    [IsDomain (T ⊗[K] A)] (c : Affine L T) (f : RingedMap L (source T A))
    [IsAlgClosed K] [Algebra.FiniteType K T] [IsFractionRing T E] [∀ y, IsLocalRing (L y)]

local notation "ev" => AffineGroup.specialize
local notation "Q₀" => FractionRing (T ⊗[K] A)
local notation "tmap" => Algebra.TensorProduct.map

include ho in
theorem tested_specialization (hf : Matches X o c f) (r : R)
    {a b : T ⊗[K] A}
    (he : ∀ x : preimage f.cont O, (f.app O (baseOn o.regular le_rfl r)).val x *
      algebraMap _ Q₀ b = algebraMap _ Q₀ a) (g : G.Point K) :
    algebraMap R E (X.act g r) * (ev T g b : E) = (ev T g a : E) := by
  obtain ⟨v, u, hv, hu⟩ := (c.localRing ⊥ _).mp (o.regular (X.act g r) _ (c.generic_in ho))
  have eq : u * ev T g b = v * ev T g a := by
    by_contra hne
    have hn := mul_ne_zero (show v ≠ 0 from hv) (sub_ne_zero.mpr hne)
    obtain ⟨p, hm, hp, hd⟩ := c.closed_avoiding ho hn
    have hv' : v ∉ p.asIdeal := fun h => hd (p.asIdeal.mul_mem_right _ h)
    let := hm
    obtain ⟨χ, hχ⟩ := Vertex.maximal_character K p.asIdeal
    have hvχ : χ v ≠ 0 := fun h => hv' (hχ ▸ (show v ∈ RingHom.ker χ from h))
    let k := χ u / χ v
    have hk : u - algebraMap K T k * v ∈ p.asIdeal := by
      rw [← hχ, RingHom.mem_ker, map_sub, map_mul, χ.commutes]
      exact sub_eq_zero.mpr (div_mul_cancel₀ (χ u) hvχ).symm
    have ht := evaluate_residue o c f hf p hm hp g r hv' hu hk he
    have hval (z w : T) (h : z - algebraMap K T k * w ∈ p.asIdeal) : χ z = k * χ w := by
      rw [← hχ, RingHom.mem_ker, map_sub, map_mul, χ.commutes] at h
      exact sub_eq_zero.mp h
    apply hd
    apply p.asIdeal.mul_mem_left
    rw [← hχ, RingHom.mem_ker, map_sub, map_mul, map_mul, hval _ _ hk, hval _ _ ht,
      mul_assoc, mul_left_comm k, sub_self]
  apply mul_left_cancel₀ (ne_zero_of_avoids (P := (⊥ : PrimeSpectrum T).asIdeal) hv)
  rw [← mul_assoc, mul_comm (v : E), hu]
  exact congrArg Subtype.val eq

variable [IsDomain (E ⊗[K] A)] [Algebra.FiniteType K A] [CharP K 2]

omit [TopologicalSpace Y] [PreirreducibleSpace Y] [∀ y, IsLocalRing (L y)]
  [Algebra.FiniteType K T] [IsFractionRing T E] in
theorem recover_generic (red : G.Reductive) (r : R) (z : Q₀) (a b : T ⊗[K] A)
    (hb : b ≠ 0) (he : z * algebraMap _ Q₀ b = algebraMap _ Q₀ a)
    (hs : ∀ g : G.Point K, algebraMap R E (X.act g r) * (ev T g b : E) = (ev T g a : E)) :
    intoField T A z = rational X E (algebraMap R E r) := by
  let j := tmap T.val (AlgHom.id K A)
  have h : coact X E r * j b = j a := by
    apply (G.separating_of_smooth red.smooth).specialize_ext
    intro g
    unfold j
    rw [map_mul, specialize_coact, specialize_map, specialize_map]
    exact hs g
  let i := algebraMap (E ⊗[K] A) (FractionRing (E ⊗[K] A))
  have hn : chart T A b ≠ 0 := fun e => hb (chart_inj (e.trans (map_zero _).symm))
  apply mul_right_cancel₀ hn
  have hx := congrArg (intoField T A) he
  rw [map_mul, intoField_base, intoField_base] at hx
  rw [hx, rational_base]
  exact (congrArg i h.symm).trans (map_mul i (coact X E r) (j b))

section Denominator
variable {S : Type} [CommRing S] [Algebra K S] [IsDomain S]
    {U : Opens (PrimeSpectrum S)}

omit [IsAlgClosed K] [CharP K 2] in
theorem common_denominator (s : Sec (Base.rings K S (FractionRing S)) U) (x : U) :
    ∃ a b : S, b ≠ 0 ∧ ∀ y : U, s.val y * algebraMap S (FractionRing S) b =
      algebraMap S (FractionRing S) a := by
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (nonZeroDivisors S) (s.val x)
  exact ⟨a, b, nonZeroDivisors.coe_ne_zero b, fun y => by rw [constant_field s y x]; exact he⟩

end Denominator

set_option maxHeartbeats 400000 in
include ho in
theorem agreement_of_closed_points (red : G.Reductive) (hf : Matches X o c f) :
    f.Agrees o (intoField T A) (rational X E) := by
  obtain ⟨p, hm, hp, _⟩ := c.closed_avoiding ho (one_ne_zero : (1 : T) ≠ 0)
  obtain ⟨hx, _⟩ := hf p hm hp 1
  let x : preimage f.cont O := ⟨over p (1 : G.Point K), hx⟩
  refine ⟨x.val, x.property, fun r => ?_⟩
  let s := f.app O (baseOn o.regular le_rfl r)
  obtain ⟨a, b, hb, he⟩ := common_denominator (S := T ⊗[K] A) (K := K) s x
  exact recover_generic (X := X) red r (s.val x) a b hb (he x)
    (tested_specialization o ho c f hf r (a := a) (b := b) he)

end
end Char2Atlas.Product
