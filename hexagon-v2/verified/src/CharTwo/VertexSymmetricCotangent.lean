import CharTwo.VertexSymmetricQuotient

/-!
# Cotangent space and the linear generator

No smoothness assumption is needed for the identification of the
cotangent quotient with the dual of the Lie algebra.
-/

namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem jetCovector_sq_zero {a : A} (ha : a ∈ G.m ^ 2) : G.jetCovector a = 0 := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro x hx y hy
    apply LinearMap.ext
    intro v
    rw [jetCovector_apply, v.property x y, (G.mem_m x).mp hx, (G.mem_m y).mp hy,
      zero_mul, zero_mul, add_zero, LinearMap.zero_apply]
  · intro x y hx hy
    rw [map_add,hx,hy,add_zero]

theorem jetCovector_ker {a : A} (ha : a ∈ G.m ^ 1) :
    G.jetCovector a = 0 ↔ a ∈ G.m ^ 2 := by
  refine ⟨fun h => ?_, G.jetCovector_sq_zero⟩
  have he := G.linearSymbol_detect (h.trans (map_zero G.jetCovector).symm)
  rw [map_zero, G.linearSymbol_mem ha, term_eq_zero_iff] at he
  exact he

def cotangentMap : levelSpace K (adic G.m) 1 →ₗ[K] Module.Dual K G.lie :=
  G.jetCovector.comp (levelSpace K (adic G.m) 1).subtype

theorem cotangentMap_ker :
    G.cotangentMap.ker = nextSpace K (adic G.m) 1 := by
  ext x
  rw [LinearMap.mem_ker, mem_nextSpace]
  exact G.jetCovector_ker x.property

variable [CharP K 2] [Algebra.FiniteType K A]

theorem cotangentMap_surjective : Function.Surjective G.cotangentMap := by
  intro ℓ
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective ℓ
  exact ⟨⟨G.centered a,by change G.centered a ∈ G.m ^ 1; rw [pow_one]; exact G.centered_mem a⟩,
    G.jetCovector_centered a⟩

/-- The actual first ideal quotient, without choosing a basis of the Lie algebra. -/
def cotangentIso : layerQuotient K (adic G.m) 1 ≃ₗ[K] Module.Dual K G.lie :=
  (Submodule.quotEquivOfEq _ _ G.cotangentMap_ker.symm).trans
    (G.cotangentMap.quotKerEquivOfSurjective G.cotangentMap_surjective)

theorem cotangentIso_apply {a : A} (ha : a ∈ G.m ^ 1) :
    G.cotangentIso (layerClass K (adic G.m) 1 a ha) = G.jetCovector a := by
  rw [cotangentIso, layerClass, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem cotangentIso_pair {a : A} (ha : a ∈ G.m ^ 1) (z : G.lie) :
    G.cotangentIso (layerClass K (adic G.m) 1 a ha) z = z.val.lin a := by
  rw [G.cotangentIso_apply ha, G.jetCovector_apply]

end
end CharTwo.AffineGroup
