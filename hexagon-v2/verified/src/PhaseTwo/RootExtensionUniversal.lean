import PhaseTwo.RootExtension

/-! # Maps from a root extension to a reduced algebra -/
namespace PhaseTwo.RootExtension
noncomputable section
open CharTwo CharTwo.AffineGroup
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K R S T : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
variable (s : Set R) (v : R →ₐ[K] S)

theorem generator (K : Type) [Field K] [CharP K 2] [Algebra K R] {a : R} (ha : a ∈ s) :
    ∃ b : adjoin K s, b^2 = inclusion K s a :=
  ⟨⟨_,generator_mem K ha⟩,rfl⟩

theorem generators (h : ∀ a ∈ s, ∃ c : S, c^2 = v a) (x : adjoin K s) :
    ∃ c : S, c^2 = v (original K s x) := by
  let := (square K R).toAlgebra
  have aux (z : Untwist K R) (hz : z ∈ Algebra.adjoin R (Untwist.of K R '' s)) :
      ∃ c : S, c^2 = v ((Untwist.of K R).symm z) := by
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      exact h b hb
    | algebraMap a =>
      exact ⟨v a,(map_pow v a 2).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x+y,by rw [AffineGroup.add_sq K,hx,hy,map_add,map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x*y,by rw [mul_pow,hx,hy,map_mul,map_mul]⟩
  exact aux x.val x.property

theorem unique [IsReduced S] {w w' : adjoin K s →ₐ[K] S}
    (h : w.comp (inclusion K s) = w'.comp (inclusion K s)) : w = w' := by
  apply AlgHom.ext
  intro x
  apply sq_injective K
  rw [← map_pow,← map_pow,← exponent]
  exact DFunLike.congr_fun h (original K s x)

theorem lift_iff [IsReduced S] :
    (∃! w : adjoin K s →ₐ[K] S, w.comp (inclusion K s) = v) ↔
      ∀ a ∈ s, ∃ c : S, c^2 = v a := by
  constructor
  · rintro ⟨w,rfl,_⟩ a ha
    obtain ⟨b,hb⟩ := generator s K ha
    exact ⟨w b,by rw [← map_pow,hb];rfl⟩
  intro h
  let f := v.toRingHom.comp (original K s)
  have hf (c : K) : f (algebraMap K _ c) = algebraMap K S c ^ 2 := by
    rw [← (inclusion K s).commutes]
    change v (original K s (inclusion K s _)) = _
    rw [original_inclusion,map_pow,v.commutes]
  obtain ⟨w,hw,_⟩ := root_hom f hf (generators s v h)
  have he : w.comp (inclusion K s) = v := by
    apply AlgHom.ext
    intro a
    apply sq_injective K
    rw [AlgHom.comp_apply,← hw,← map_pow]
    rfl
  exact ⟨w,he,fun _ hw' => unique s (hw'.trans he.symm)⟩

theorem bijective_iff (K : Type) [Field K] [CharP K 2] [Algebra K R] [IsReduced R] :
    Function.Bijective (inclusion K s) ↔ ∀ a ∈ s, ∃ c : R, c^2 = a := by
  constructor
  · intro h a ha
    obtain ⟨b,hb⟩ := generator s K ha
    obtain ⟨c,rfl⟩ := h.surjective b
    exact ⟨c,h.injective (by rw [map_pow,hb])⟩
  intro h
  refine ⟨inclusion_injective K s,fun b => ?_⟩
  obtain ⟨a,ha⟩ := generators s (AlgHom.id K R) h b
  exact ⟨a,original_injective K s ha⟩

end
end PhaseTwo.RootExtension
