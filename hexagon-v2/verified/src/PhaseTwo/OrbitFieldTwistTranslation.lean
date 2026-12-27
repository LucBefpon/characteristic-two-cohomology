import PhaseTwo.OrbitFieldTwist
import PhaseTwo.OrbitFieldChainRight

/-! # The rational left action on right invariants of an arbitrary closed subscheme -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open OrbitFieldChain


theorem translation_tensor {R : Type} [CommRing R] [Algebra K R]
    (g : G.Point R) (a : A) :
    tensorMap A g.eval (G.leftRegular.ρ a) =
      ((G.input R)⁻¹ * Point.extend (includeLeft : R →ₐ[K] R ⊗[K] A) g).eval a := by
  rw [← G.leftRegular_point,point_def]
  generalize G.leftRegular.ρ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul b c =>
    rw [tensorMap,Algebra.TensorProduct.map_tmul,productMap_apply_tmul]
    change g.eval b ⊗ₜ[K] c = (g.eval b ⊗ₜ[K] (1 : A)) * ((1 : R) ⊗ₜ[K] c)
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem right_stable (I : Ideal A) (u : G.Dual) {a : A} (ha : a ∈ right G I) :
    G.leftRegular.rep.action u a ∈ right G I := by
  intro R _ _ g j hj
  let l : R →ₐ[K] R ⊗[K] A := includeLeft
  have ht : I ≤ RingHom.ker (Point.extend l j).eval.toRingHom := by
    intro b hb
    change l (j.eval b) = 0
    rw [show j.eval b = 0 from hj hb,map_zero]
  change (g*j).eval (Bar.FiniteGroup.slice u.lin (G.leftRegular.ρ a)) =
    g.eval (Bar.FiniteGroup.slice u.lin (G.leftRegular.ρ a))
  rw [← slice_tensorMap,← slice_tensorMap,translation_tensor,translation_tensor,
    map_mul,← mul_assoc,ha _ _ _ ht]

theorem translation_exists (G : AffineGroup K A) (I : Ideal A) :
    ∃! U : G.AlgebraAction (right G I), U.Equivariant G.leftRegular (right G I).val := by
  obtain ⟨U,hu⟩ := AlgebraAction.exists_of_injective G.leftRegular (right G I).val
    Subtype.val_injective (fun u a => ⟨⟨_,right_stable I u a.property⟩,rfl⟩)
  refine ⟨U,hu,fun V hv => equal_of_coaction ?_⟩
  apply AlgHom.ext
  intro a
  apply tensorMap_inj A (right G I).val Subtype.val_injective
  exact (AlgebraAction.equivariant_iff.mp hv a).symm.trans
    (AlgebraAction.equivariant_iff.mp hu a)

def translation (G : AffineGroup K A) (I : Ideal A) : G.AlgebraAction (right G I) :=
  (translation_exists G I).exists.choose

theorem translation_inclusion (G : AffineGroup K A) (I : Ideal A) :
    (translation G I).Equivariant G.leftRegular (right G I).val :=
  (translation_exists G I).exists.choose_spec

end
end PhaseTwo.OrbitField
