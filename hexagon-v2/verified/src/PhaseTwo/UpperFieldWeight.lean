import PhaseTwo.UpperFieldModel
import PhaseTwo.UpperFieldTorus

/-! # Split torus comparison on the Frobenius twist -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L S : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [Algebra.FiniteType K A] [CommRing S] [Algebra L S]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

open Lattice AddMonoidAlgebra
variable [IsAlgClosed L] {d : F.Data} (p : Geometric X Y e) (u : Upper v F)
    (a : d.UpperIso p.ordinary)
variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}

/-- A ground-field torus chart whose geometric parametrization is the
Frobenius transform of the flag chart. -/
def Matches (F : (G.extendField L).Flag) (σ : (splitTorus K F.rank).Hom G.frobeniusTwist) :
    Prop := ∀ t, (σ.scalarExtension L).point (squared K t) =
      (G.relativeFrobenius.scalarExtension L).point (F.T.τ t)

variable (hs : Matches F σ)
include hs

theorem weight_model (x : (v.scalarExtension L).invariants p.action) (b : F.P) :
    (p.action.alongHom (σ.scalarExtension L)).ρ x.val =
      x.val ⊗ₜ[L] ((1:L) ⊗ₜ[K] single b (1:K)) ↔
    ∀ i : d.Λ, i.val ≠ b → (model p u a x).coeff i = 0 := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  rw [eigen_points sep,← model_weight]
  constructor
  · intro hx t
    have h := hx (squared K t)
    rwa [hs t,squared_eval] at h
  intro hx g
  obtain ⟨t,rfl⟩ := squared_surjective K g
  rw [hs t,squared_eval,hx t]

theorem weight_form (x : v.invariants X) (b : F.P) :
    Weight σ X b x.val ↔ ∀ i : d.Λ, i.val ≠ b → (form p u a x).coeff i = 0 := by
  have h := weight_model p u a hs (restrict p.scalar p.coaction v x) b
  rw [restrict_val] at h
  have he := HeightKernel.along_scalar p.scalar p.coaction σ
  refine Iff.trans ?_ h
  constructor
  · intro hx
    rw [he,hx,p.scalar.coactionMap_tmul]
  intro hx
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  have hm := eigen_part p.scalar he hx f
  rwa [p.scalar.part_apply,hf,one_smul] at hm

end PhaseTwo.UpperField
