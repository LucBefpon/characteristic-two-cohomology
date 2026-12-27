import FrobBridgeClosed

/-! The actual closed inclusion. Its direct image is naturally identified
with the atlas reduced sheaf, and its kernel with the vanishing ideal. -/
namespace FrobBridge.Closed
open CategoryTheory TopologicalSpace Char2Atlas Char2Atlas.Reduced Space
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} [∀ y, IsLocalRing (L y)] {Z : Set Y}
    {U V : Opens Y}

def cut (Z : Set Y) (U : Opens Y) : Opens Z := preimage continuous_subtype_val U

def compare (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)]
    (hz : IsClosed Z) (U : Opens Y) :
    Sections L Z (ambient hz (cut Z U)) ≃+* Sections L Z U where
  __ := res L Z (subset_ambient hz U)
  invFun := extend L hz (trace hz U)
  left_inv := restrict_extend hz _ _
  right_inv := extend_restrict hz _ _

theorem compare_natural (hz : IsClosed Z) (i : V ≤ U)
    (s : Sections L Z (ambient hz (cut Z U))) :
    res L Z i (compare L hz U s) = compare L hz V
      (res L Z (ambient_mono hz (preimage_le continuous_subtype_val i)) s) := rfl

def quotient (L : Y → Subalgebra K E) [∀ y, IsLocalRing (L y)]
    (hz : IsClosed Z) (U : Opens Y) :
    Sec L U →+* Sections L Z (ambient hz (cut Z U)) :=
  (compare L hz U).symm.toRingHom.comp (reduce L Z U)

theorem compare_quotient (hz : IsClosed Z) (s : Sec L U) :
    compare L hz U (quotient L hz U s) = reduce L Z U s :=
  (compare L hz U).apply_symm_apply _

theorem quotient_natural (hz : IsClosed Z) (i : V ≤ U) (s : Sec L U) :
    res L Z (ambient_mono hz (preimage_le continuous_subtype_val i)) (quotient L hz U s) =
    quotient L hz V (restrict i s) := by
  apply (compare L hz V).injective
  rw [←compare_natural, compare_quotient, compare_quotient, Reduced.natural]

theorem quotient_stalk (hz : IsClosed Z) (x : Z) (h : x.val ∈ U) (s : Sec L U) :
    atGerm L hz (x := x) (A := cut Z U) h (quotient L hz U s) =
      Ideal.Quotient.mk (germIdeal L Z x.val) (germ L ⟨x.val,h⟩ s) :=
  congrArg (fun v : Sections L Z U => v.val ⟨x.val,h⟩) (compare_quotient hz s)

theorem quotient_local (hz : IsClosed Z) (x : Z) (h : x.val ∈ U) (s : Sec L U) :
    IsUnit (atGerm L hz (x := x) (A := cut Z U) h (quotient L hz U s)) →
    IsUnit (germ L ⟨x.val,h⟩ s) := by
  rw [quotient_stalk]
  let := fibre_nontrivial L x
  let := IsLocalHom.of_surjective (Ideal.Quotient.mk (germIdeal L Z x.val))
    Ideal.Quotient.mk_surjective
  exact fun hu => IsLocalHom.map_nonunit _ hu

variable [CharP K 2]

def embed (r : Representatives L) (hz : IsClosed Z) : space r hz ⟶ atlas L r where
  pt := Subtype.val
  cont := continuous_subtype_val
  app := quotient L hz
  natural i s := quotient_natural hz i s
  localOnGerms _ x h s := quotient_local hz x h s

omit [CharP K 2] in
theorem kernel (r : Representatives L) (hz : IsClosed Z) (U : Opens Y) :
    RingHom.ker (quotient L hz U) = vanishing L Z U := by
  rw [←Reduced.kernel r]
  apply Ideal.ext
  intro s
  rw [RingHom.mem_ker, RingHom.mem_ker, ←(compare L hz U).injective.eq_iff
    (a := quotient L hz U s), compare_quotient, map_zero]

/-- The comparison on the direct image of the actual structure sheaf. -/
def pushEquiv (r : Representatives L) (hz : IsClosed Z) (U : Opens Y) :
    (space r hz).obj (preimage (embed r hz).cont U) ≃+* Sections L Z U :=
  compare L hz U

theorem push_reduction (r : Representatives L) (hz : IsClosed Z) (s : Sec L U) :
    pushEquiv r hz U ((embed r hz).app U s) = reduce L Z U s := compare_quotient hz s

#print axioms compare_natural
#print axioms quotient_stalk
#print axioms embed
#print axioms kernel
#print axioms pushEquiv
#print axioms push_reduction

end
end FrobBridge.Closed
