import CharTwo.SymbolBiOrderLinear

/-! # The image filtration on a height quotient, represented by intersections -/

noncomputable section
namespace CharTwo.Increasing
set_option autoImplicit false

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (J : Increasing K B)
  (P : Submodule K B) (m : ℤ)

abbrev meetAt : Submodule K B := P ⊓ J.space m

def meetClass : J.meetAt P m →ₗ[K] J.stepImage P m :=
  ((J.stepClass m).comp (Submodule.inclusion inf_le_right)).codRestrict _ fun x =>
    ⟨⟨x.val,x.property.2⟩,x.property.1,rfl⟩

theorem meetClass_val (x : J.meetAt P m) :
    (J.meetClass P m x).val = J.stepClass m ⟨x.val,x.property.2⟩ := rfl

theorem meetClass_surjective : Function.Surjective (J.meetClass P m) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x.val,hx,x.property⟩,rfl⟩

theorem meetClass_zero (x : J.meetAt P m) :
    J.meetClass P m x = 0 ↔ x.val ∈ J.space (m-1) := by
  rw [Subtype.ext_iff, J.meetClass_val]
  exact J.stepClass_zero_iff _

theorem meetClass_exact :
    Function.Exact (Submodule.inclusion (show J.meetAt P (m-1) ≤ J.meetAt P m from
        inf_le_inf_left _ (J.mono (by omega)))) (J.meetClass P m) := by
  apply LinearMap.exact_iff.mpr
  rw [Submodule.range_inclusion]
  ext x
  rw [LinearMap.mem_ker,J.meetClass_zero]
  exact ⟨fun h => ⟨x.property.1,h⟩,fun h => h.2⟩

def previousMeet : Submodule K (J.meetAt P m) :=
  (J.meetAt P (m-1)).comap (J.meetAt P m).subtype

def meetLift : (J.meetAt P m ⧸ J.previousMeet P m) →ₗ[K] J.stepImage P m :=
  (J.previousMeet P m).liftQ (J.meetClass P m)
    (fun x h => (J.meetClass_zero P m x).mpr h.2)

theorem meetLift_mk (x : J.meetAt P m) :
    J.meetLift P m (Submodule.Quotient.mk x) = J.meetClass P m x := rfl

/-- The induced subspace is the quotient of the two intersections. -/
def meetEquiv : (J.meetAt P m ⧸ J.previousMeet P m) ≃ₗ[K] J.stepImage P m :=
  LinearEquiv.ofBijective (J.meetLift P m) (by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [J.meetLift_mk,J.meetClass_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.property.1,hx⟩
    · intro y
      obtain ⟨x,rfl⟩ := J.meetClass_surjective P m y
      exact ⟨Submodule.Quotient.mk x,rfl⟩)

theorem meetEquiv_mk (x : J.meetAt P m) :
    J.meetEquiv P m (Submodule.Quotient.mk x) = J.meetClass P m x := rfl

theorem meetEquiv_symm_class (x : J.meetAt P m) :
    (J.meetEquiv P m).symm (J.meetClass P m x) = Submodule.Quotient.mk x :=
  (J.meetEquiv P m).symm_apply_apply (Submodule.Quotient.mk x)

/-- Representatives for a homogeneous element in the image of a subspace. -/
theorem stepPart_single (x : J.stepQuotient m) :
    DirectSum.lof K ℤ J.stepQuotient m x ∈ J.stepPart P ↔ x ∈ J.stepImage P m := by
  rw [J.mem_stepPart]
  have ht : DirectSum.component K ℤ J.stepQuotient m
      (DirectSum.lof K ℤ J.stepQuotient m x) = x := by
    rw [DirectSum.component.of]
    simp
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := h m
    exact ⟨y,hy,he.trans ht⟩
  · rintro ⟨y,hy,rfl⟩ i
    by_cases hi : m = i
    · subst i
      exact ⟨y,hy,ht.symm⟩
    · refine ⟨0,P.zero_mem,?_⟩
      change J.stepClass i 0 = DirectSum.component K ℤ J.stepQuotient i
        (DirectSum.lof K ℤ J.stepQuotient m _)
      rw [map_zero, DirectSum.component.of,dite_eq_right hi]

theorem stepImage_mono {P Q : Submodule K B} (h : P ≤ Q) :
    J.stepImage P m ≤ J.stepImage Q m :=
  Submodule.map_mono (Submodule.comap_mono h)

theorem stepImage_top : J.stepImage ⊤ m = ⊤ := by
  rw [stepImage,Submodule.comap_top,Submodule.map_top,LinearMap.range_eq_top]
  exact J.stepClass_surjective m

end CharTwo.Increasing
