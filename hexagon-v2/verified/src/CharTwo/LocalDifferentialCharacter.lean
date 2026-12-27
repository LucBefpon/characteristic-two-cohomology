import CharTwo.LocalDominant
import CharTwo.SymbolCoordinates

/-!
# Differentiating torus characters on the actual distribution algebra

The cocharacter pairing controls brackets with toral elements by
differentiating the pointwise weight identity. Restriction of a
regular function suffices for this calculation.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} {x v : G.lie}

theorem localAd_dual (g : G.Point K) (x : G.lie) :
    (localAd g x).val = G.pointDual g * x.val * G.pointDual g⁻¹ := by
  apply Dual.ext
  intro z
  have h := G.adj_base g⁻¹ x.val.lin
  rw [adj,← base_inv,inv_inv] at h
  exact (LinearMap.congr_fun h z).symm

theorem localAd_pull (g t : G.Point K) (z : A) :
    t.eval ((conjugate g⁻¹).pull z) = (g * t * g⁻¹).eval z := by
  change ((conjugate g⁻¹).point t).eval _ = _
  rw [conjugate_point,← base_inv,inv_inv]
  rfl

namespace Torus
variable (T : G.Torus r) {a : Lattice r}

def charLift (a : Lattice r) : A := (T.character_regular a).choose

theorem charLift_eval (a : Lattice r) (t : TorusPoints K r) :
    (T.τ t).eval (T.charLift a) = (character a t : K) := (T.character_regular a).choose_spec t

theorem charLift_origin (a : Lattice r) : G.ε (T.charLift a) = 1 := by
  have h := T.charLift_eval a 1
  rwa [map_one,Point.one_eval,Algebra.algebraMap_self_apply,character_one,Units.val_one] at h

def dChar (a : Lattice r) : G.lie →ₗ[K] K := G.jetCovector (T.charLift a)

theorem dChar_apply (a : Lattice r) (x : G.lie) :
    T.dChar a x = x.val.lin (T.charLift a) := rfl

theorem dChar_eq (hx : x ∈ subgroupLie T.τ.range) (a : Lattice r) {z : A}
    (hz : ∀ t, (T.τ t).eval z = (character a t : K)) : T.dChar a x = x.val.lin z :=
  T.tangent_restrict hx (fun t => (T.charLift_eval a t).trans (hz t).symm)

theorem dChar_zero (hx : x ∈ subgroupLie T.τ.range) : T.dChar 0 x = 0 := by
  rw [T.dChar_eq hx _ (z := 1) (by intro t;rw [character_zero,map_one,Units.val_one])]
  exact ((mem_lie _).mp x.property).one

theorem dChar_add (hx : x ∈ subgroupLie T.τ.range) (a b : Lattice r) :
    T.dChar (a+b) x = T.dChar a x + T.dChar b x := by
  rw [T.dChar_eq hx _ (z := T.charLift a * T.charLift b) (by intro t;rw [map_mul,character_add,Units.val_mul,T.charLift_eval,T.charLift_eval]),
    x.property,T.charLift_origin,T.charLift_origin,one_mul,one_mul,add_comm]
  rfl

theorem dChar_neg (hx : x ∈ subgroupLie T.τ.range) (a : Lattice r) :
    T.dChar (-a) x = -T.dChar a x := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← T.dChar_add hx,neg_add_cancel,T.dChar_zero hx]

theorem dChar_detect (hx : x ∈ subgroupLie T.τ.range) (h : ∀ a, T.dChar a x = 0) : x = 0 := by
  apply T.tangent_detect hx
  intro a b hb
  rw [← T.dChar_eq hx a hb,h]

theorem tangent_weight_zero (hx : x ∈ subgroupLie T.τ.range) : T.Weight 0 x := by
  intro t
  rw [character_zero,Units.val_one,one_smul]
  apply Subtype.ext
  apply Dual.ext
  intro z
  rw [localAd,Hom.tangent_apply]
  apply T.tangent_restrict hx
  intro u
  rw [localAd_pull,← map_mul,← map_inv,← map_mul,mul_comm t,mul_inv_cancel_right]

theorem weight_dual (hv : T.Weight a v) (t : TorusPoints K r) :
    G.pointDual (T.τ t) * v.val = (character a t : K) • (v.val * G.pointDual (T.τ t)) := by
  have h := congrArg Subtype.val (hv t)
  rw [localAd_dual,Submodule.coe_smul_of_tower] at h
  have he := congrArg (fun u => u * G.pointDual (T.τ t)) h
  rw [mul_assoc _ (G.pointDual _),← map_mul,inv_mul_cancel,map_one,mul_one,smul_mul_assoc] at he
  exact he

variable [CharP K 2] [Algebra.FiniteType K A]

theorem tangent_ad (hx : x ∈ subgroupLie T.τ.range) (hv : T.Weight a v) :
    G.model.ad x v = T.dChar a x • v := by
  apply Subtype.ext
  rw [G.model_ad]
  apply Dual.ext
  intro z
  have he : (x.val * v.val).lin z = x.val.lin (T.charLift a * slice v.val.lin (G.Δ z)) := by
    rw [G.dual_left]
    apply T.tangent_restrict hx
    intro t
    rw [map_mul,T.charLift_eval]
    change (G.pointDual (T.τ t)).lin _ = _ * (G.pointDual (T.τ t)).lin _
    rw [← G.dual_left,← G.dual_right,T.weight_dual hv]
    rfl
  have he' : G.ε (slice v.val.lin (G.Δ z)) = v.val.lin z := by
    change (1 : G.Dual).lin _ = _
    rw [← G.dual_right,mul_one]
  rw [Dual.lin_add,LinearMap.add_apply,he,x.property,T.charLift_origin,one_mul,he',
    ← G.dual_right,add_comm ((v.val * x.val).lin z),add_assoc,twice K,add_zero,mul_comm]
  rfl

end Torus
end
end CharTwo.AffineGroup
