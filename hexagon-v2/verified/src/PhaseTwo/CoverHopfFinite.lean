import PhaseTwo.CoverHopfDef

/-! # Finite type over the field of definition -/

namespace PhaseTwo.CoverHopf
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {R S B C : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [CommRing B] [Algebra L B] [Algebra K B] [IsScalarTower K L B]
    [CommRing C] [Algebra L C] [Algebra K C] [IsScalarTower K L C]
    {i : R →ₐ[K] B} {j : S →ₐ[K] C}


/-- A finite set of generators after extension has only finitely many
coefficients relative to a vector-space basis of the larger field.
These coefficients generate the original algebra. -/
theorem finite_type [Algebra.FiniteType L B] (h : Scalar.Extends K L i.toRingHom) :
    Algebra.FiniteType K R := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := L) (A := B)
  choose k hk using h.expand
  let v (b : B) (r : Scalar.Idx K L) := h.part ((Scalar.basis K L).coord r) b
  let t := s.biUnion fun b => (k b).image (v b)
  let U := Algebra.adjoin K (t : Set R)
  let f := Scalar.extend L (i.comp U.val)
  have hf : Function.Surjective f := by
    rw [← AlgHom.range_eq_top,eq_top_iff,← hs]
    apply Algebra.adjoin_le
    intro b hb
    have he : ∑ r ∈ k b, Scalar.basis K L r • i (v b r) = b := hk b
    rw [← he]
    refine Subalgebra.sum_mem _ (fun r hr => Subalgebra.smul_mem _ ?_ _)
    have hv : v b r ∈ U := Algebra.subset_adjoin
      (show v b r ∈ (t : Set R) from Finset.mem_biUnion.mpr
        ⟨b,hb,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩)
    exact ⟨1 ⊗ₜ[K] (⟨v b r,hv⟩ : U),Scalar.extend_one L _ _⟩
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have mem (z : L ⊗[K] U) : h.part u (f z) ∈ U := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add,map_add]; exact U.add_mem hz hw
    | tmul c x =>
      have he : f (c ⊗ₜ[K] x) = c • i.toRingHom x.val := by
        rw [← Scalar.smul_one,map_smul]
        exact congrArg (c • ·) (Scalar.extend_one L (i.comp U.val) x)
      rw [he,h.part_smul]
      exact U.smul_mem x.property _
  refine ⟨t,eq_top_iff.mpr ?_⟩
  intro r _
  obtain ⟨z,hz⟩ := hf (i.toRingHom r)
  have he := mem z
  rwa [hz,h.part_apply,hu,one_smul] at he


end
end PhaseTwo.CoverHopf
