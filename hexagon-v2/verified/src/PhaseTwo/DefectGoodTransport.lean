import PhaseTwo.DefectGoodRetraction

/-!
# Translation between normal models

If an element of G conjugates both the reduced stabilizers and their
infinitesimal kernels, right translation identifies the two normal models.
The isomorphism intertwines the full group actions.
-/

namespace PhaseTwo.DefectGood
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B C E : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing E] [Algebra K E] {G : AffineGroup K A}
    {J J' : Subgroup (G.Point K)} {L L' : Submodule K G.lie} {u : G.Point K}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {Z : G.AlgebraAction E}

structure Matches (u : G.Point K) (J : Subgroup (G.Point K)) (L : Submodule K G.lie)
    (J' : Subgroup (G.Point K)) (L' : Submodule K G.lie) : Prop where
  points : ∀ g, g ∈ J' ↔ u⁻¹ * g * u ∈ J
  tangent : ∀ v, v ∈ L' ↔ localAd u⁻¹ v ∈ L

namespace Matches
variable (h : Matches u J L J' L')

include h in
theorem symm : Matches u⁻¹ J' L' J L := by
  constructor
  · intro g
    rw [h.points,inv_inv,show u⁻¹ * (u * g * u⁻¹) * u = g from by group]
  intro v
  rw [h.tangent,inv_inv,← localAd_mul,inv_mul_cancel,localAd_one]

include h in
theorem maps {a : A} (ha : a ∈ stationary J L) : G.regularR u a ∈ stationary J' L' := by
  constructor
  · intro g hg
    change G.regularR g (G.regularR u a) = _
    have hgu : G.regularR (u⁻¹ * g * u) a = a := ha.1 _ ((h.points g).mp hg)
    rw [← mul_apply_eq_comp,← map_mul,show g * u = u * (u⁻¹ * g * u) from by group,
      map_mul,mul_apply_eq_comp,hgu]
  · intro v hv
    have he := Cartier.conjugate u (localAd u⁻¹ v) a
    rw [ha.2 _ ((h.tangent v).mp hv),map_zero,← localAd_mul,mul_inv_cancel,localAd_one] at he
    exact he.symm

def equiv (h : Matches u J L J' L') : stationary J L ≃ₐ[K] stationary J' L' where
  toFun a := ⟨G.regularR u a.val,h.maps a.property⟩
  invFun a := ⟨G.regularR u⁻¹ a.val,h.symm.maps a.property⟩
  left_inv a := by
    apply Subtype.ext
    change G.regularR u⁻¹ (G.regularR u a.val) = a.val
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  right_inv a := by
    apply Subtype.ext
    change G.regularR u (G.regularR u⁻¹ a.val) = a.val
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  map_mul' a b := Subtype.ext (map_mul (G.rightPull u) a.val b.val)
  map_add' a b := Subtype.ext (map_add (G.rightPull u) a.val b.val)
  commutes' k := Subtype.ext ((G.rightPull u).commutes k)

theorem equiv_apply (a : stationary J L) : (h.equiv a).val = G.regularR u a.val := rfl

theorem rational [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] (s : G.Smooth) :
    RationalIso (stationaryAction s J L) (stationaryAction s J' L') h.equiv := by
  apply rationalIso_of_points (G.separating_of_smooth s)
  intro g a
  apply Subtype.ext
  rw [stationary_act,h.equiv_apply,h.equiv_apply,stationary_act,G.commutesLR]

end Matches

theorem normalizes_post {i : B →ₐ[K] C} {e : C ≃ₐ[K] E}
    (hi : Normalizes X Y i) (he : RationalIso Y Z e) :
    Normalizes X Z (e.toAlgHom.comp i) := by
  let := hi.target
  let := hi.normal
  refine ⟨hi.domain,Function.Injective.isDomain e.symm e.symm.injective,
    IsIntegrallyClosed.of_equiv e.toRingEquiv,e.injective.comp hi.injective,?_,?_,?_,?_⟩
  · apply equivariant_action.mpr
    intro t b
    exact (Equivariant.on_rep he.forward t (i b)).trans
      (congrArg e (Equivariant.on_rep hi.equivariant t b))
  · exact (RingHom.Finite.of_surjective e.toRingEquiv.toRingHom e.surjective).comp hi.finite
  · intro a
    obtain ⟨c,rfl⟩ := e.surjective a
    obtain ⟨b,hb⟩ := hi.squares c
    exact ⟨b,(congrArg e hb).trans (map_pow e c 2)⟩
  · intro a
    obtain ⟨c,rfl⟩ := e.surjective a
    obtain ⟨b,b',hb',hb⟩ := hi.birational c
    exact ⟨b,b',hb',(map_mul e c (i b')).symm.trans (congrArg e hb)⟩

def SplitAlgebra.transport (r : SplitAlgebra X Y) {e : C ≃ₐ[K] E} (he : RationalIso Y Z e) :
    SplitAlgebra X Z where
  incl := r.incl.comp e.symm.toAlgHom
  proj := e.toLinearMap.comp r.proj
  left_inv z := (congrArg e (r.left_inv (e.symm z))).trans (e.apply_symm_apply z)
  linear z x := by
    change e (r.proj (r.incl (e.symm z) * x)) = z * e (r.proj x)
    rw [r.linear,map_mul,e.apply_symm_apply]
  incl_act g z := by
    change r.incl (e.symm (Z.act g z)) = X.act g (r.incl (e.symm z))
    rw [← he.symm.act,r.incl_act]
  proj_act g x := by
    change e (r.proj (X.act g x)) = Z.act g (e (r.proj x))
    rw [r.proj_act,he.act]

end
end PhaseTwo.DefectGood
