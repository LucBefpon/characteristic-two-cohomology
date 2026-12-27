import PhaseTwo.SquarePairBase

/-! # Scaling cone points, including over imperfect and finite fields -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {R : Type} [CommRing R] [Algebra K R] [IsReduced R]
variable (p : G.Cone →ₐ[K] R) (t : R)

theorem scales_derivation :
    DerivesAt (1 : G.Point R) (t • (G.conePoints p).val) := by
  intro a b
  simp only [LinearMap.smul_apply,smul_eq_mul,(G.conePoints p).property.1 a b]
  ring

theorem scales_square :
    G.conv (t • (G.conePoints p).val) (t • (G.conePoints p).val) = 0 := by
  let v := (G.conePoints p).val
  have he : G.conv (t • v) (t • v) = t ^ 2 • G.conv v v := by
    apply LinearMap.ext
    intro a
    rw [LinearMap.smul_apply,G.conv_apply,G.conv_apply,smul_eq_mul]
    generalize G.Δ a = z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,mul_add]
    | tmul a b =>
      rw [pair_tmul,pair_tmul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      ring
  exact he.trans (by rw [show G.conv v v = 0 from (G.conePoints p).property.2,smul_zero])

def scalePoint : G.Cone →ₐ[K] R :=
  G.conePoints.symm ⟨_,scales_derivation p t,scales_square p t⟩

theorem scalePoint_vector :
    G.vector ((scalePoint p t).comp G.polyD.restrict) = t • G.vector (p.comp G.polyD.restrict) :=
  congrArg Subtype.val (G.conePoints.apply_symm_apply _)

theorem scale_one : scalePoint p 1 = p := by
  apply G.conePoints.injective
  exact Subtype.ext ((scalePoint_vector p 1).trans (one_smul R _))

variable {S : Type} [CommRing S] [Algebra K S] [IsReduced S]

theorem scale_map (u : R →ₐ[K] S) :
    u.comp (scalePoint p t) = scalePoint (u.comp p) (u t) := by
  apply G.conePoints.injective
  apply Subtype.ext
  change G.vector ((u.comp (scalePoint p t)).comp G.polyD.restrict) =
    G.vector ((scalePoint _ _).comp G.polyD.restrict)
  rw [scalePoint_vector,AlgHom.comp_assoc,G.vector_comp,scalePoint_vector]
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,AlgHom.toLinearMap_apply,map_mul]
  rfl

end
end PhaseTwo.LineField
