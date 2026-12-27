import CharTwo.SmoothNormal
import CharTwo.SymbolBiaction

/-! # Integral closedness of the right-stabilizer invariant ring -/
namespace CharTwo
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- A fraction in the source which is integral lies in the target normal
domain. Cancellation of a denominator then puts it back in the source. -/
theorem normal_of_cancel [IsDomain A] [IsIntegrallyClosed A] (f : B →ₐ[K] A)
    (hf : Function.Injective f)
    (hc : ∀ (a : A) (b : B), b ≠ 0 → a * f b ∈ f.range → a ∈ f.range) :
    IsIntegrallyClosed B := by
  let := Function.Injective.isDomain f hf
  let g := (algebraMap A (FractionRing A)).comp f.toRingHom
  have hg : Function.Injective g := (IsFractionRing.injective A _).comp hf
  let F : FractionRing B →+* FractionRing A := IsFractionRing.lift hg
  have commute (x : B) :
      F (algebraMap B (FractionRing B) x) = algebraMap A (FractionRing A) (f x) :=
    IsFractionRing.lift_algebraMap hg x
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro z hz
  have hint : IsIntegral A (F z) :=
    hz.map_of_comp_eq f.toRingHom F (RingHom.ext fun x => (commute x).symm)
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance hint
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective B z
  have hy' := nonZeroDivisors.ne_zero hy
  have hden : algebraMap B (FractionRing B) y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr hy'
  have hp : f x = a * f y := by
    have h := congrArg F ((div_eq_iff hden).mp he)
    rw [map_mul, commute, commute, ← ha, ← map_mul] at h
    exact IsFractionRing.injective A _ h
  obtain ⟨b,hb⟩ := hc a y hy' ⟨x,hp⟩
  change f b = a at hb
  refine ⟨b, F.injective ?_⟩
  rw [commute, hb, ha]

namespace AffineGroup
variable (G : AffineGroup K A)

/-- Right translation invariants of a subgroup of geometric points. -/
def rightInvariants (J : Subgroup (G.Point K)) : Subalgebra K A where
  carrier := {a | ∀ g ∈ J, G.rightPull g a = a}
  zero_mem' _ _ := map_zero _
  one_mem' _ _ := map_one _
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  mul_mem' ha hb g hg := by rw [map_mul, ha g hg, hb g hg]
  algebraMap_mem' c g _ := (G.rightPull g).commutes c

theorem mem_rightInvariants (J : Subgroup (G.Point K)) (a : A) :
    a ∈ G.rightInvariants J ↔ ∀ g ∈ J, G.rightPull g a = a := Iff.rfl

theorem rightInvariants_normal [IsDomain A] [IsIntegrallyClosed A] (J : Subgroup (G.Point K)) :
    IsIntegrallyClosed (G.rightInvariants J) := by
  apply normal_of_cancel (G.rightInvariants J).val (fun _ _ h => Subtype.ext h)
  intro a b hb h
  obtain ⟨z,hz⟩ := h
  have hb' : b.val ≠ 0 := fun he => hb (Subtype.ext he)
  refine ⟨⟨a, ?_⟩, rfl⟩
  intro g hg
  have he := z.property g hg
  change z.val = a * b.val at hz
  rw [hz, map_mul, b.property g hg] at he
  exact mul_right_cancel₀ hb' he

end AffineGroup
end
end CharTwo
