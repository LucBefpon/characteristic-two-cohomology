import PhaseTwo.UpperFieldPairFactor
import PhaseTwo.UpperFieldPairGeometry

/-! # Descent of normalization and its application to the contracting subgroup -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {L : Type} [Field L] [Algebra K L]
    {E : Subgroup ((G.extendField L).Point L)}
    (p : Decomposes (f.scalarExtension L) (v.scalarExtension L) E)

def Normalizes (f : D.Hom G) (v : H.Hom G) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (t : D.Point S) (u : H.Point S),
    f.point t * v.point u * (f.point t)⁻¹ ∈ (v.point (R := S)).range

theorem extend_hom (L : Type) [Field L] [Algebra K L] (v : H.Hom G) (u : H.Point S) :
    Commutator.pointHom L (v.point u) =
      (v.scalarExtension L).point (Commutator.pointHom L u) := by
  apply (G.restrictPoint L _).injective
  rw [v.scalarExtension_point L]
  change G.restrictPoint L _ ((G.restrictPoint L _).symm _) =
    v.point (H.restrictPoint L _ ((H.restrictPoint L _).symm _))
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  rfl

theorem extend_mem (L : Type) [Field L] [Algebra K L] (hv : v.ClosedImmersion)
    (x : G.Point S) :
    Commutator.pointHom L x ∈ ((v.scalarExtension L).point (R := L ⊗[K] S)).range ↔
      x ∈ (v.point (R := S)).range := by
  constructor
  · intro h
    apply (hv.points _).mpr
    intro a ha
    have ha' : (1:L) ⊗ₜ[K] a ∈ RingHom.ker (v.scalarExtension L).pull.toRingHom := by
      change (v.scalarExtension L).pull _ = 0
      rw [v.scalarExtension_pull,show v.pull a = 0 from ha,TensorProduct.tmul_zero]
    have he : (Commutator.extendPoint L x).eval (Scalar.incl K L A a) = 0 :=
      ((ABReview.closed_scalar L hv).points _).mp h ha'
    rw [Commutator.extend_eval] at he
    exact (Scalar.Extends.original K L S).injective (he.trans (map_zero _).symm)
  rintro ⟨u,rfl⟩
  exact ⟨_,(extend_hom L v u).symm⟩

theorem Normalizes.descend (h : Normalizes (f.scalarExtension L) (v.scalarExtension L))
    (hv : v.ClosedImmersion) : Normalizes f v := by
  intro S _ _ t u
  rw [← extend_mem L hv,map_mul,map_mul,map_inv,extend_hom,extend_hom]
  exact h _ _ _

theorem half_normalizes [IsAlgClosed K] [Algebra.FiniteType K A]
    {r : ℕ} (T : G.Torus r) (η : Lattice r)
    (hf : ∀ (S : Type) [CommRing S] [Algebra K S],
      (f.point (R := S)).range = ((Hull.incl T.τ.range).point (R := S)).range)
    (hv : ∀ (S : Type) [CommRing S] [Algebra K S],
      (v.point (R := S)).range = ((Hull.incl (T.rising η)).point (R := S)).range) :
    Normalizes f v := by
  intro S _ _ t u
  let h : T.half η = T.half η := rfl
  obtain ⟨x,hx⟩ := (hf S).le (show f.point t ∈ (f.point (R := S)).range from ⟨t,rfl⟩)
  obtain ⟨y,hy⟩ := (hv S).le (show v.point u ∈ (v.point (R := S)).range from ⟨u,rfl⟩)
  have he : (Torus.schemeProjection h).point ((Torus.torusInto h).point x *
      (Torus.risingInto h).point y * ((Torus.torusInto h).point x)⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,Torus.schemeProjection_rising,mul_one,mul_inv_cancel]
  obtain ⟨w,hw⟩ := (Torus.schemeProjection_kernel h _).mp he
  rw [hv S,← hx,← hy]
  refine ⟨w,?_⟩
  have e := congrArg (Hull.incl (T.half η)).point hw
  rw [map_mul,map_mul,map_inv] at e
  exact e

end PhaseTwo.UpperField
