import PhaseTwo.UpperFieldTorus

/-! # Restricting rational algebra isomorphisms to scheme invariants -/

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

variable {S : Type} [CommRing S] [Algebra K S] {X : G.AlgebraAction R}
    {Y : G.AlgebraAction S} {f : R →ₐ[K] S} {g : R ≃ₐ[K] S}

theorem map_inv (v : H.Hom G) (hf : X.Equivariant Y f) {x : R}
    (hx : x ∈ v.invariants X) : f x ∈ v.invariants Y := by
  intro T _ _ p u
  exact (DFunLike.congr_fun (hf p (v.point u)) x).trans (hx T (p.comp f) u)

theorem map_weight {n : ℕ} {σ : (splitTorus K n).Hom G} (hf : X.Equivariant Y f)
    {b : Lattice n} {x : R} (hx : Weight σ X b x) : Weight σ Y b (f x) := by
  rw [weight_test] at hx ⊢
  intro T _ _ p t
  exact (DFunLike.congr_fun (hf p (σ.point ⟨SplitMap.eval K t⟩)) x).trans
    (hx T (p.comp f) t)

def iso (v : H.Hom G) (hg : RationalIso X Y g) : v.invariants X ≃ₐ[K] v.invariants Y where
  toFun x := ⟨g x.val,map_inv v hg.forward x.property⟩
  invFun y := ⟨g.symm y.val,map_inv v hg.backward y.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  commutes' c := Subtype.ext (g.commutes c)

theorem iso_val (v : H.Hom G) (hg : RationalIso X Y g) (x : v.invariants X) :
    (iso v hg x).val = g x.val := rfl

theorem iso_weight {n : ℕ} (σ : (splitTorus K n).Hom G) (hg : RationalIso X Y g)
    (b : Lattice n) (x : R) : Weight σ Y b (g x) ↔ Weight σ X b x := by
  refine ⟨fun hx => ?_,map_weight hg.forward⟩
  have h : Weight σ X b (g.symm (g x)) := map_weight hg.backward hx
  rwa [AlgEquiv.symm_apply_apply] at h

end PhaseTwo.UpperField
