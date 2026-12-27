import PhaseTwo.OrbitFieldChainBase
import CharTwo.GeoBase

/-! # Intersections with relative squares in a geometrically reduced equalizer -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar
variable [CharP K 2]


/-- If the target is geometrically reduced, each coefficient of an
extended root is in the same equalizer as its ground square. -/
theorem slice_root (f g : A →ₐ[K] B) [IsReduced (L ⊗[K] B)] {a : A} (ha : f a = g a)
    {z : L ⊗[K] A} (hz : z^2 = (1:L) ⊗ₜ[K] a) (u : L →ₗ[K] K) :
    f (slice u z) = g (slice u z) := by
  let t (e : A →ₐ[K] B) := Algebra.TensorProduct.map (AlgHom.id K L) e
  have ht : t f z = t g z := by
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    refine ⟨2,?_⟩
    rw [AffineGroup.sub_sq K,← map_pow,← map_pow,hz]
    simp only [t,Algebra.TensorProduct.map_tmul,ha,sub_self]
  change f.toLinearMap (slice u z) = g.toLinearMap (slice u z)
  rw [slice_natural,slice_natural]
  exact congrArg (slice u) ht

theorem relative_equalizer (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (f g : A →ₐ[K] B) [IsReduced (L ⊗[K] B)] (U : Subalgebra K A)
    (hU : ∀ a, a ∈ U ↔ f a = g a) : U ⊓ squares K A = relative U := by
  refine le_antisymm ?_ (relative_inf U)
  rintro a ⟨ha,hb⟩
  obtain ⟨z,hz⟩ := (squares_iff (L := L) a).mp hb
  exact relative_of_root hz fun u => (hU _).mpr (slice_root f g ((hU _).mp ha) hz u)

variable [Algebra.FiniteType K A]

theorem right_equalizer (s : G.Smooth) (I : Ideal A)
    (hI : IsReduced (AlgebraicClosure K ⊗[K] (A ⧸ I))) :
    right G I ⊓ squares K A = relative (right G I) := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let := s.reduced_tensor L
  let := Geometric.reduced_tensor (R := L ⊗[K] A) hI
  let : IsReduced (L ⊗[K] (A ⊗[K] (A ⧸ I))) :=
    isReduced_of_injective _ (Algebra.TensorProduct.assoc K K K L A (A ⧸ I)).symm.injective
  exact relative_equalizer L (left G I * test G I).eval (left G I).eval _ (right_test G I)

end
end PhaseTwo.OrbitFieldChain
