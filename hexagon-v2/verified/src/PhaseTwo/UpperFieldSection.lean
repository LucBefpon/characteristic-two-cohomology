import PhaseTwo.UpperFieldRight

/-!
# Geometric covariance as two equalities in coordinate rings

Right translation uses the non-inverted parameter. Consequently a
section for μ has right weight −μ with this action convention.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField GroundSection
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)
variable (x : L ⊗[K] Relative.Twist K A) (μ : F.P)
open AddMonoidAlgebra

include hs red

theorem right_torus :
    ((G.frobeniusTwist.extendField L).rightRegular.alongHom
      (σ.scalarExtension L)).ρ x = x ⊗ₜ[L] ((1:L) ⊗ₜ[K] single (-μ) (1:K)) ↔
    ∀ g, ∀ t ∈ d.weights.torus,
      points G L x (g*t⁻¹) = d.weights.χ μ t ^ 2 * points G L x g := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  rw [eigen_points sep]
  constructor
  · rintro h g _ ⟨t,rfl⟩
    have ht := h (squared K t⁻¹)
    rw [hs t⁻¹,squared_eval,character_neg,character_inv,inv_inv] at ht
    change _ = F.T.χ μ (F.T.τ t) ^ 2 * _
    rw [F.T.χ_apply,← map_inv]
    exact (right_scalar_iff red x _ _).mp ht g
  intro h z
  obtain ⟨t,rfl⟩ := squared_surjective K z
  rw [hs t,squared_eval,character_neg]
  apply (right_scalar_iff red x _ _).mpr
  intro g
  have ht := h g (F.T.τ t⁻¹) ⟨t⁻¹,rfl⟩
  change _ = F.T.χ μ (F.T.τ t⁻¹) ^ 2 * _ at ht
  rwa [F.T.χ_apply,character_inv,map_inv,inv_inv] at ht

theorem section_laws (a : Relative.Twist K A) :
    a ∈ induced d μ ↔
      a ∈ (hs.lower red d).incl.invariants G.frobeniusTwist.rightRegular ∧
      Weight σ G.frobeniusTwist.rightRegular (-μ) a := by
  let J := G.frobeniusTwist
  let b := Scalar.Extends.original K L (Relative.Twist K A)
  have he := right_scalar (G := J) (L := L)
  have ht := HeightKernel.along_scalar b he σ
  have hu := invariant_spaces b he (hs.lower red d).incl
  have hv := right_lower hs red d (Scalar.incl K L (Relative.Twist K A) a)
  have hw := right_torus hs red d (Scalar.incl K L (Relative.Twist K A) a) μ
  change _ ∈ (((hs.lower red d).incl.scalarExtension L).invariants
      (G.frobeniusTwist.extendField L).rightRegular).toSubmodule ↔ _ at hv
  rw [← hu,mem_ground_extend] at hv
  rw [ht] at hw
  constructor
  · intro h
    refine ⟨hv.mpr h.1,?_⟩
    obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
    have hl := eigen_part b ht (a := single (-μ) (1:K))
      ((right_torus hs red d (Scalar.incl K L (Relative.Twist K A) a) μ).mpr h.2) p
    rwa [b.part_apply,hp,one_smul] at hl
  rintro ⟨h,w⟩
  refine ⟨hv.mp h,hw.mp ?_⟩
  unfold Weight at w
  rw [w,b.coactionMap_tmul]

end PhaseTwo.UpperField
