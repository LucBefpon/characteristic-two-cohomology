import PhaseTwo.ABFamilyOrder

/-! # Scheme-valued uniqueness for a multiplicative equivariant splitting -/

namespace PhaseTwo.ABFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    {S : Type} [CommRing S] [Algebra K S]
open Algebra.TensorProduct
variable {red : G.Reductive} {f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T}

theorem quadratic (red : G.Reductive) (f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T)
    (m : ℕ) (hm : 0 < m) (hr : ∀ u, Raises (coeff (splitting red) f u) m)
    (u : S →ₗ[K] K) (p : ℕ) (x : G.FirstExt) (hx : x ∈ G.FirstExtq p)
    (q : ℕ) (y : G.FirstExt) (hy : y ∈ G.FirstExtq q) :
    coeff (splitting red) f u (x*y) -
      (coeff (splitting red) f u x * y + x * coeff (splitting red) f u y) ∈
      extTail G (p+q+m+1) := by
  have hd := (raises_iff m).mp hr
  rw [← (splitting_spec red).mem_F_iff, error_formula]
  exact (mem_iff _ _).mp
    (order_mul (show p+q+m+1 ≤ p+m+(q+m) by omega) (hd p x hx) (hd q y hy)) u

theorem IsFamily.delta_zero (h : IsFamily red f) (x : G.FirstExt) :
    delta (splitting red) f x = 0 := by
  have hr : ∀ u, Raises (coeff (splitting red) f u) 1 :=
    (raises_iff 1).mpr (lifts_iff.mp h.lifts)
  have he := coeff_action (splitting red) f (splitting_spec red).equivariant.forward h.equivariant
  have hz := simultaneous red (I := S →ₗ[K] K) _ he hr (quadratic red f)
  apply slice_ext
  intro u
  rw [← coeff_apply, hz, map_zero, map_zero]

theorem IsFamily.tmul (h : IsFamily red f) (s : S) (x : G.FirstExt) :
    f (s ⊗ₜ[K] x) = s ⊗ₜ[K] splitting red x := by
  have he : f (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] splitting red x :=
    sub_eq_zero.mp (h.delta_zero x)
  have hs (z : G.FirstExt) : s ⊗ₜ[K] z = s • ((1 : S) ⊗ₜ[K] z) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hm (v : S ⊗[K] G.FirstExt) : f (s • v) = s • f v := f.toLinearMap.map_smul _ _
  rw [hs, hm, he, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Multiplicativity and equivariance rule out all nonconstant families,
including infinitesimal deformations. -/
theorem family_iff : IsFamily red f ↔ f = (constant red S).toAlgHom := by
  constructor
  · intro h
    apply Algebra.TensorProduct.ext'
    intro s x
    exact (h.tmul s x).trans (constant_tmul red s x).symm
  · rintro rfl
    exact constant_family red S

theorem unique_family (red : G.Reductive) (S : Type) [CommRing S] [Algebra K S] :
    ∃! f : S ⊗[K] G.FirstExt →ₐ[S] S ⊗[K] G.T, IsFamily red f :=
  ⟨(constant red S).toAlgHom, constant_family red S, fun _ h => family_iff.mp h⟩

theorem unique_iso (red : G.Reductive) (S : Type) [CommRing S] [Algebra K S] :
    ∃! e : S ⊗[K] G.FirstExt ≃ₐ[S] S ⊗[K] G.T, IsFamily red e.toAlgHom :=
  ⟨constant red S, constant_family red S,
    fun _ h => AlgEquiv.coe_toAlgHom_injective (family_iff.mp h)⟩

end
end PhaseTwo.ABFamily
