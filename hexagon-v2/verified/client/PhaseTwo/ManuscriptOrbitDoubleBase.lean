import PhaseTwo.ManuscriptOrbitDoubleRings
import PhaseTwo.HeightTower
import PhaseTwo.OrbitGroundFaceHeight
import PhaseTwo.OrbitFieldRational

/-!
# The field extensions needed for the residue fields of the two families

The geometric comparison for orbit closures gives the result over
algebraically closed extension fields. The tower comparison descends it
to arbitrary residue fields. Twisting the height presentation commutes
with geometric extension by the squared coefficient calculation.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

open _root_.PhaseTwo.HeightField

variable [CharP K 2]

def Geometric (K R : Type) [Field K] [CommRing R] [Algebra K R] : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [CharP E 2] [IsAlgClosed E],
    Properties E (E ⊗[K] R)

theorem Geometric.at_field (L : Type) [Field L] [Algebra K L] (h : Geometric K R) :
    Properties L (L ⊗[K] R) := by
  let E := AlgebraicClosure L
  let : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  have t := intermediate_extends (Scalar.Extends.original K L R) (Scalar.Extends.original K E R)
  exact (h E).descend t

omit [CharP K 2] in
theorem Geometric.of_equiv (e : S ≃ₐ[K] R) (h : Geometric K R) : Geometric K S := by
  intro E _ _ _ _
  exact (h E).of_equiv (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e)

variable [IsAlgClosed K] [CharP L 2] [IsAlgClosed L]

def squareCoord (p : L →ₗ[K] K) : L →ₗ[K] K where
  toFun a := frobenius K 2 (p ((frobeniusEquiv L 2).symm a))
  map_add' a b := by rw [map_add,map_add,map_add]
  map_smul' c a := by
    obtain ⟨d,rfl⟩ := (frobeniusEquiv K 2).surjective c
    obtain ⟨b,rfl⟩ := (frobeniusEquiv L 2).surjective a
    have he : (frobeniusEquiv K 2) d • (frobeniusEquiv L 2) b =
        (frobeniusEquiv L 2) (d • b) := by
      change d^2 • b^2 = (d • b)^2
      rw [Algebra.smul_def,Algebra.smul_def,map_pow,mul_pow]
    rw [he,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,map_smul,
      smul_eq_mul,map_mul]
    rfl

theorem squareCoord_apply (p : L →ₗ[K] K) (a : L) :
    squareCoord p (a^2) = (p a)^2 := by
  change frobenius K 2 (p ((frobeniusEquiv L 2).symm (frobeniusEquiv L 2 a))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

variable {B : Type} [CommRing B] [Algebra L B] {i : R →+* B}

def inverseTwist (i : R →+* B) : Untwist K R →+* Untwist L B :=
  (Untwist.of L _).toRingHom.comp (i.comp (Untwist.of K _).symm.toRingHom)

theorem untwist_scalar (h : Scalar.Extends K L i) :
    Scalar.Extends K L (inverseTwist (K := K) (L := L) i) := by
  apply Scalar.Extends.recognize
  · intro c
    change Untwist.of L B (i (algebraMap K R (c^2))) =
      Untwist.of L B (algebraMap L B (algebraMap K L c ^ 2))
    rw [h.scalar,map_pow]
  · intro x
    obtain ⟨z,rfl⟩ := (Untwist.of L B).surjective x
    obtain ⟨s,hs⟩ := h.expand z
    rw [← hs,map_sum]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (Scalar.basis K L j) (by decide : 0 < 2)
    rw [← ha,← Untwist.smul_of]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Untwist.of K _ _,rfl⟩)
  intro s v hv j hj
  let p := (Scalar.basis K L).coord j
  have he : ∑ k ∈ s, (Scalar.basis K L k)^2 • i (v k).val = 0 := by
    apply (Untwist.of L B).injective
    rw [map_sum,map_zero]
    simp_rw [← Untwist.smul_of]
    exact hv
  have hm := congrArg (h.part (squareCoord p)) he
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j hj,h.part_smul,squareCoord_apply] at hm
  · simp only [p,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same,
      one_pow,one_smul] at hm
    exact (Untwist.of K R).symm.injective (hm.trans (map_zero _).symm)
  intro k _ hk
  rw [h.part_smul,squareCoord_apply]
  simp only [p,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne hk.symm,
    zero_pow (by decide : 2 ≠ 0),zero_smul]

end PhaseTwo.ManuscriptOrbit.Double
