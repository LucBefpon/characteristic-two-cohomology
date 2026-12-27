import PhaseTwo.ManuscriptEmbeddingModelCoordinates
import CharTwo.ActionSubquotient

/-!
# Invariant subvarieties inherit the action on the homogeneous cone
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {T : Subalgebra K E} {q : T →ₐ[K] S}
    {W : Type} [CommRing W] [Algebra K W] {V : G.AlgebraAction W}

variable [IsDomain R] [CharP R 2]

theorem InvariantPoint.product (hp : InvariantPoint X (RingHom.ker q)) (g : G.Point K)
    {x y z : T} (hx : q x = 0) (he : translate X E g x * (y : E) = (z : E)) :
    q z = 0 := by
  obtain ⟨L,I,hs,_,hi⟩ := hp
  obtain ⟨h₁,hx'⟩ := hs.base x
  obtain ⟨h₂,_⟩ := hs.base y
  obtain ⟨h₃,hz'⟩ := hs.base z
  have hxI : (x : E) ∈ idealSet I := ⟨h₁,hx'.mpr hx⟩
  obtain ⟨ht,ht'⟩ := hi.group g _ hxI
  apply hz'.mp
  have ha : (⟨algebraMap T E z,h₃⟩ : L) =
      ⟨_,ht⟩ * (⟨_,h₂⟩ : L) := Subtype.ext he.symm
  rw [ha]
  exact Ideal.mul_mem_right _ _ ht'

theorem action_on_cone (sep : G.separating) (tr : Trivialization X V T)
    (hp : InvariantPoint X (RingHom.ker q)) (f : W →ₐ[K] Polynomial S)
    (hf : ∀ w i, q (tr.f i w) = (f w).coeff i) :
    ∃ Z : G.AlgebraAction f.range, V.Equivariant Z f.rangeRestrict := by
  have hk (g : G.Point K) (w : W) (h : f w = 0) : f (V.act g w) = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [← hf,Polynomial.coeff_zero]
    have ht : q (tr.f i w) = 0 := by rw [hf,h,Polynomial.coeff_zero]
    exact InvariantPoint.product hp g (y := (tr.f 1 (V.act g tr.v))^i) ht
      (by rw [Subalgebra.coe_pow];exact tr.shift g w i)
  let M := LinearMap.ker f.rangeRestrict.toLinearMap
  have hm (g : G.Point K) (w : W) (hw : w ∈ M) : V.rep.onPoints g w ∈ M := by
    rw [V.act_rep]
    change f.rangeRestrict (V.act g w) = 0
    apply Subtype.ext
    exact hk g w (congrArg Subtype.val (show f.rangeRestrict w = 0 from hw))
  apply V.exists_of_surjective _ f.rangeRestrict_surjective
  intro u w hw
  exact Representation.stable_of_points sep V.rep M hm hw u

end
end PhaseTwo.ManuscriptEmbedding.Model
