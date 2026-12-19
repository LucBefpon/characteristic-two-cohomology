import CharTwo.VertexSchemeWeight
import CharTwo.LocalDifferentialCharacter

/-!
# Characters on the torus scheme and their eigenspaces

The coefficient of an integral weight belongs to the actual torus
coordinate ring. Its group-like identity follows from density on the
two factors. The weight criterion on a rational module is then an
identity over every test algebra.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A M S : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

structure GroupLike (G : AffineGroup K A) (c : A) : Prop where
  one : G.ε c = 1
  mul : G.Δ c = c ⊗ₜ[K] c

namespace GroupLike
variable {c : A}

theorem of_points (hd : G.separating) (h₁ : (1 : G.Point K).eval c = 1)
    (hm : ∀ x y : G.Point K, (x*y).eval c = x.eval c * y.eval c) : G.GroupLike c := by
  constructor
  · rwa [Point.one_eval,Algebra.algebraMap_self_apply] at h₁
  apply hd.tensor
  intro y
  rw [Bar.FiniteGroup.slice_simple]
  apply hd
  intro x
  change (G.pointDual x).lin (Bar.FiniteGroup.slice (G.pointDual y).lin (G.Δ c)) =
    x.eval (y.eval c • c)
  rw [←G.dual_left,←map_mul,G.pointDual_apply,hm,map_smul,smul_eq_mul,mul_comm]

variable (h : G.GroupLike c)
include h

theorem eval_one : (1 : G.Point S).eval c = 1 := by rw [Point.one_eval,h.one,map_one]

theorem eval_mul (x y : G.Point S) : (x*y).eval c = x.eval c * y.eval c := by
  rw [Point.mul_eval,h.mul,Algebra.TensorProduct.productMap_apply_tmul]

def character (S : Type) [CommRing S] [Algebra K S] : G.Point S →* Sˣ where
  toFun g := ⟨g.eval c,g⁻¹.eval c,by rw [←h.eval_mul,mul_inv_cancel,h.eval_one],
    by rw [←h.eval_mul,inv_mul_cancel,h.eval_one]⟩
  map_one' := Units.ext h.eval_one
  map_mul' x y := Units.ext (h.eval_mul x y)

theorem value (g : G.Point S) : (h.character S g : S) = g.eval c := rfl

end GroupLike

namespace Hull
variable (H : Subgroup (G.Point K))

theorem groupLike (hc : G.Closed (H : Set (G.Point K))) (c : Coord H)
    (h₁ : (member H H.one_mem).eval c = 1)
    (hm : ∀ (x y : G.Point K) (hx : x ∈ H) (hy : y ∈ H),
      (member H (H.mul_mem hx hy)).eval c = (member H hx).eval c * (member H hy).eval c) :
    (scheme H).GroupLike c := by
  apply GroupLike.of_points (separating H)
  · have e : member H H.one_mem = 1 := point_inj H (by rw [incl_member,map_one])
    rwa [←e]
  intro x y
  obtain ⟨x,hx,rfl⟩ := member_onto H hc x
  obtain ⟨y,hy,rfl⟩ := member_onto H hc y
  have e : member H (H.mul_mem hx hy) = member H hx * member H hy :=
    point_inj H (by rw [incl_member,map_mul,incl_member,incl_member])
  rw [←e,hm]

end Hull

namespace Torus
variable {r : ℕ} (T : G.Torus r) (a : Lattice r)

def characterCoord : Hull.Coord T.τ.range := Hull.π T.τ.range (T.charLift a)

theorem characterCoord_eval (t : TorusPoints K r) :
    (Hull.member T.τ.range (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)).eval (T.characterCoord a) =
      (character a t : K) := T.charLift_eval a t

theorem characterCoord_groupLike : (Hull.scheme T.τ.range).GroupLike (T.characterCoord a) := by
  apply Hull.groupLike T.τ.range T.closed
  · change (1 : G.Point K).eval (T.charLift a) = 1
    rw [Point.one_eval,T.charLift_origin,map_one]
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  change (T.τ x*T.τ y).eval (T.charLift a) = (T.τ x).eval (T.charLift a) *
    (T.τ y).eval (T.charLift a)
  rw [←map_mul,T.charLift_eval,T.charLift_eval,T.charLift_eval,character_mul,Units.val_mul]

end Torus

namespace Flag.Data
variable [Infinite K] {F : G.Flag} (d : F.Data) (V : G.Representation M) (a : F.P) (x : M)

theorem weight_coaction :
    x ∈ d.weight V a ↔ Representation.restrictCoefficients F.T.τ.range V x =
      x ⊗ₜ[K] F.T.characterCoord a := by
  rw [weight,d.eig_iff,Representation.eigen_iff_ground F.T.τ.range V F.T.closed]
  constructor
  · rintro h _ ⟨t,rfl⟩
    exact (h t).trans (congrArg (· • x) (F.T.characterCoord_eval a t).symm)
  intro h t
  exact (h _ ⟨t,rfl⟩).trans (congrArg (· • x) (F.T.characterCoord_eval a t))

theorem weight_test :
    x ∈ d.weight V a ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (t : (Hull.scheme F.T.τ.range).Point S),
        V.onTest S ((Hull.incl F.T.τ.range).point t) (1 ⊗ₜ[K] x) =
          ((F.T.characterCoord_groupLike a).character S t : S) ⊗ₜ[K] x :=
  (d.weight_coaction V a x).trans
    (Representation.eigen_iff_test F.T.τ.range V (F.T.characterCoord a) x)

end Flag.Data
end
end CharTwo.AffineGroup
