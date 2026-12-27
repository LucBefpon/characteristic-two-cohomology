import TargetBridgeFractions

/-! The structure sheaf by locally uniform fractions and its stalks.
The same proof works on the given open of a spectrum. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000

variable {Y R : Type} [TopologicalSpace Y] [CommRing R] (p : Y → PrimeSpectrum R)
    (hp : Continuous p) (K : Type) [Field K] [Algebra K R] {U V : Opens Y}

namespace Fractions

theorem glue {ι : Type} (W : ι → Opens Y) (i : ∀ a, W a ≤ U)
    (cover : ∀ x : U, ∃ a, x.val ∈ W a) (s : ∀ a, Sec p K (W a))
    (agree : ∀ a b, res p K (inf_le_left : W a ⊓ W b ≤ W a) (s a) = res p K inf_le_right (s b)) :
    ∃! t : Sec p K U, ∀ a, res p K (i a) t = s a := by
  choose a ha using cover
  let t : ∀ x : U, Local p x.val := fun x => (s (a x)).val ⟨x.val, ha x⟩
  have e (x : U) (b : ι) (m : x.val ∈ W b) : t x = (s b).val ⟨x.val,m⟩ :=
    congrArg (value p K (U := W (a x) ⊓ W b) (x := x.val) ⟨ha x, m⟩) (agree _ _)
  have ht : Regular p t := by
    intro x
    obtain ⟨B, m, j, r, d, h⟩ := (s (a x)).property ⟨x.val,ha x⟩
    refine ⟨B, m, j.trans (i _), r, d, fun y => ?_⟩
    rw [e _ (a x) (j y.property)]
    exact h y
  refine ⟨⟨t, ht⟩, fun b => Subtype.ext (funext fun y => e _ b y.property), ?_⟩
  intro u hu
  apply Subtype.ext
  funext x
  exact congrArg (value p K (U := W (a x)) (x := x.val) (ha x)) (hu (a x))

include hp in
theorem rep (x : Y) (v : Local p x) :
    ∃ (W : Opens Y) (m : x ∈ W) (s : Sec p K W), value p K m s = v := by
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (p x).asIdeal.primeCompl v
  let W : Opens Y := ⟨p ⁻¹' (basicOpen b.val : Set _), (basicOpen b.val).isOpen.preimage hp⟩
  let t : ∀ y : W, Local p y.val := fun y =>
    IsLocalization.mk' _ a (⟨b.val, y.property⟩ : (p y.val).asIdeal.primeCompl)
  have ht : Regular p t := fun y =>
    ⟨W, y.property, le_rfl, a, b.val, fun z => ⟨z.property,
      IsLocalization.mk'_spec _ a (⟨b.val, z.property⟩ : (p z.val).asIdeal.primeCompl)⟩⟩
  exact ⟨W, b.property, ⟨t, ht⟩, rfl⟩

include hp in
theorem zero_near {x : Y} (hx : x ∈ U) (s : Sec p K U) (hz : value p K hx s = 0) :
    ∃ (W : Opens Y) (_ : x ∈ W) (i : W ≤ U), res p K i s = 0 := by
  obtain ⟨V, m, j, a, b, e⟩ := s.property ⟨x,hx⟩
  have he : value p K hx s * inc p x b = inc p x a := (e ⟨x,m⟩).2
  rw [hz, zero_mul] at he
  obtain ⟨d, hd⟩ := (IsLocalization.map_eq_zero_iff (p x).asIdeal.primeCompl
    (Local p x) a).mp he.symm
  let B : Opens Y := ⟨p ⁻¹' (basicOpen d.val : Set _), (basicOpen d.val).isOpen.preimage hp⟩
  refine ⟨V ⊓ B, ⟨m,d.property⟩, inf_le_left.trans j, Subtype.ext ?_⟩
  funext y
  obtain ⟨hb, eq⟩ := e ⟨y.val,y.property.1⟩
  have ha : inc p y.val a = 0 := (IsLocalization.map_eq_zero_iff
    (p y.val).asIdeal.primeCompl (Local p y.val) a).mpr ⟨⟨d.val,y.property.2⟩, hd⟩
  have unit : IsUnit (inc p y.val b) := IsLocalization.map_units _
    (⟨b,hb⟩ : (p y.val).asIdeal.primeCompl)
  exact unit.mul_right_cancel (eq.trans (ha.trans (zero_mul _).symm))

def space : LRS K Y where
  obj := Sec p K
  res := res p K
  id _ _ := rfl
  comp _ _ _ := rfl
  glue := glue p K
  stalk := Local p
  germ := value p K
  germ_res _ _ _ := rfl
  rep := rep p hp K
  eq := by
    intro U V y hu hv s t e
    let i : U ⊓ V ≤ U := inf_le_left
    let j : U ⊓ V ≤ V := inf_le_right
    have hz : value p K (U := U ⊓ V) (x := y) ⟨hu,hv⟩ (res p K i s - res p K j t) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact e
    obtain ⟨W, m, k, h⟩ := zero_near p hp K _ _ hz
    rw [map_sub, sub_eq_zero] at h
    exact ⟨W, m, k.trans i, k.trans j, h⟩

#print axioms space
#print axioms zero_near

end Fractions

abbrev Spec (K R : Type) [Field K] [CommRing R] [Algebra K R] : LRS K (PrimeSpectrum R) :=
  Fractions.space (fun x => x) continuous_id K

abbrev openSpec (K : Type) [Field K] [Algebra K R] (W : Opens (PrimeSpectrum R)) : LRS K W :=
  Fractions.space Subtype.val continuous_subtype_val K

end
end TargetBridge
