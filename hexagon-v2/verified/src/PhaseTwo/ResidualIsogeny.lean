import PhaseTwo.ResidualFactors

/-!
# The residual central isogeny

The residual subgroup and the quotient by the inverted central torus
are reductive of finite type. The comparison is finite faithfully flat,
its scheme kernel is central, and all squares descend. No smoothness of
the kernel is needed.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [CharP K 2] [IsAlgClosed K] {r : ℕ} {T : G.Torus r} {θ : G.Hom G}

namespace Factors
variable [Algebra.FiniteType K A]

def map (h : Factors H T θ) (s : G.separating) :
    (Hull.scheme H).Hom (quotientGroup s h.central) :=
  (projection s h.central).comp (Hull.incl H)

theorem source (h : Factors H T θ) (red : G.Reductive) : (Hull.scheme H).Reductive := by
  let := red.domain
  have hs := G.separating_of_smooth red.smooth
  let := source_domain (Hull.separating H) (h.injective hs) (h.squares hs)
  exact reductive (h.subgroup (no_unipotent red))

theorem target_finite (h : Factors H T θ) (red : G.Reductive) :
    Algebra.FiniteType K (G.rightInvariants T.τ.range) := by
  let := red.domain
  have hs := G.separating_of_smooth red.smooth
  let := source_domain (Hull.separating H) (h.injective hs) (h.squares hs)
  exact square_type (h.injective hs) (h.squares hs)

omit [Algebra.FiniteType K A] in
theorem bijective (h : Factors H T θ) (s : G.separating) :
    Function.Bijective ((h.map s).point (R := K)) :=
  point_bijective (π := h.map s) (h.injective s) (h.squares s)

theorem target (h : Factors H T θ) (red : G.Reductive) :
    (quotientGroup (G.separating_of_smooth red.smooth) h.central).Reductive := by
  let := red.domain
  let := h.target_finite red
  exact reductive (no_unipotent_of_bijective (h.subgroup (no_unipotent red)) _ (h.bijective _))

theorem central_isogeny (h : Factors H T θ) (red : G.Reductive) :
    CentralIsogeny (h.map (G.separating_of_smooth red.smooth)) := by
  let := red.domain
  have s := G.separating_of_smooth red.smooth
  let := source_domain (Hull.separating H) (h.injective s) (h.squares s)
  refine ⟨square_finite (h.injective s) (h.squares s),
    square_faithful (π := h.map s) (h.injective s) (h.squares s),?_⟩
  intro R _ _ c hc
  obtain ⟨t,ht⟩ := (fibre s h.central ((Hull.incl H).point c)).mp hc
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Hull.point_inj H
  rw [map_mul,map_mul,← ht]
  exact Subgroup.mem_center_iff.mp (torus_central s h.central t) _

omit [Algebra.FiniteType K A] in
theorem quotient_surjective (h : Factors H T θ) (s : G.separating) :
    Function.Surjective ((projection s h.central).point (R := K)) := by
  intro x
  obtain ⟨m,hm⟩ := (h.bijective s).surjective x
  exact ⟨(Hull.incl H).point m,hm⟩

end Factors

end
end PhaseTwo.Residual
