import PhaseTwo.OrbitFieldGradedLocalBase
import PhaseTwo.ConeLinear

/-! # Homogeneous reduction of a scalar-extended tangent algebra -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

abbrev part (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra K A]
    (m : Ideal A) (r : ℕ) := (piece K m r).baseChange L

structure Comparison (u : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n) : Prop where
  onto : Function.Surjective u
  reduced : IsReduced (L ⊗[K] Tangent n)
  kernel : ∀ x, u x = 0 → x ^ 2 = 0
  image : ∀ r, u '' (part K L m r : Set _) = (part K L n r : Set _)
  linear : Set.InjOn u (part K L m 1 : Set _)

namespace Comparison
variable {u : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n} (h : Comparison u)

include h
theorem zero (x) : u x = 0 ↔ x ^ 2 = 0 := by
  have := h.reduced
  exact ⟨h.kernel x,fun hx => IsReduced.eq_zero _ ⟨2,by rw [← map_pow,hx,map_zero]⟩⟩

theorem radical : nilradical (L ⊗[K] Tangent m) = RingHom.ker u := by
  have := h.reduced
  ext x
  rw [mem_nilradical,RingHom.mem_ker]
  exact ⟨fun hx => IsReduced.eq_zero _ (hx.map u),fun hx => ⟨2,h.kernel _ hx⟩⟩

theorem nil_iff (x : L ⊗[K] Tangent m) : IsNilpotent x ↔ x^2 = 0 := by
  have := h.reduced
  exact ⟨fun hx => h.kernel x (IsReduced.eq_zero _ (hx.map u)),fun hx => ⟨2,hx⟩⟩

theorem maps {r : ℕ} {x} (hx : x ∈ part K L m r) : u x ∈ part K L n r := by
  change u x ∈ (part K L n r : Set _)
  rw [← h.image]
  exact ⟨x,hx,rfl⟩

def onPart (r : ℕ) : part K L m r →ₗ[L] part K L n r :=
  (u.toLinearMap.comp (part K L m r).subtype).codRestrict _ fun x => h.maps x.property

theorem onto_part (r : ℕ) : Function.Surjective (h.onPart r) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,he⟩ := (show x ∈ u '' (part K L m r : Set _) by rw [h.image]; exact hx)
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem first : Function.Bijective (h.onPart 1) :=
  ⟨fun x y he => Subtype.ext (h.linear x.property y.property (congrArg Subtype.val he)),h.onto_part 1⟩

def iso : Reduced (L ⊗[K] Tangent m) ≃ₐ[L] L ⊗[K] Tangent n :=
  (Ideal.quotientEquivAlgOfEq L h.radical).trans
    (Ideal.quotientKerAlgEquivOfSurjective h.onto)

theorem iso_mk (x : L ⊗[K] Tangent m) :
    h.iso (Ideal.Quotient.mk _ x) = u x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk h.onto x

theorem homogeneous (r : ℕ) :
    h.iso '' (Ideal.Quotient.mk (nilradical (L ⊗[K] Tangent m)) ''
      (part K L m r : Set _)) = (part K L n r : Set _) := by
  rw [Set.image_image]
  simp only [h.iso_mk,h.image]

end Comparison
end
end PhaseTwo.OrbitFieldGradedLocal
