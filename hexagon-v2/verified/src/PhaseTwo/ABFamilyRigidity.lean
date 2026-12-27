import PhaseTwo.ABGeometricConsequences

/-! # Infinitesimal rigidity over arbitrary ground fields -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

section Derivations
variable {k E X Y : Type} [Field k] [Field E] [Algebra k E]
    [CommRing X] [Algebra k X] [CommRing Y] [Algebra E Y] {i : X →+* Y}

theorem extend_leibniz (hi : Scalar.Extends k E i) (D : X →ₗ[k] X)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) (x y : Y) :
    linearExtension hi hi D (x * y) =
      linearExtension hi hi D x * y + x * linearExtension hi hi D y := by
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot E).mp
  apply error_span _ _ _ (hi.spans x) (hi.spans y)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  change linearExtension hi hi D (i a * i b) -
    (linearExtension hi hi D (i a) * i b + i a * linearExtension hi hi D (i b)) ∈ _
  rw [← map_mul, linearExtension_base, linearExtension_base, linearExtension_base, hD,
    map_add, map_mul, map_mul, sub_self]
  exact Submodule.zero_mem _

end Derivations

/-- Descend the absence of homogeneous raising derivations without
assuming perfectness of the field. -/
theorem no_raising (red : G.Reductive) : NoRaising G := by
  let E := AlgebraicClosure K
  let h := G.scalarExt_extends E
  intro m hm D hD he hd
  have hr : NoRaising (G.extendField E) := positive_equivariant_derivation_zero (red.extendField E)
  have hg (q : ℕ) (x : (G.extendField E).FirstExt)
      (hx : x ∈ (G.extendField E).FirstExtq q) :
      linearExtension h h D x ∈ (G.extendField E).FirstExtq (q+m) := by
    rw [degree_span] at hx
    suffices Submodule.span E (G.scalarExt E '' (G.FirstExtq q : Set G.FirstExt)) ≤
        ((G.extendField E).FirstExtq (q+m)).comap (linearExtension h h D) from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, linearExtension_base]
    exact degree_scalar E (hd q y hy)
  have hv := hr m hm (linearExtension h h D) (extend_leibniz h D hD)
    (linearExtension_action h h G.extAction (G.extendField E).extAction
      G.extAction (G.extendField E).extAction
      (G.scalarExt_action E) (G.scalarExt_action E) D he) hg
  intro x
  apply h.injective
  rw [← linearExtension_base h h D x, hv, map_zero]

end
end PhaseTwo.ABFamily
