import SpinVacuumSquare
import SpinAxisTangent
import CharTwo.VertexMatrixConeDerivative

/-!
# Differentiating the actual Clifford spinor representation
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open CharTwo.AffineGroup.Representation
open DualTest (slope origin slope_product identityPlus origin_identityPlus slope_identityPlus)
open PhaseTwo.ManuscriptPicard.Unipotent.Compound
open scoped TensorProduct
variable [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

namespace Identification
variable (q : Identification a)

def model : Model π where
  rep T _ _ := coord.comp (q.equiv T).toMonoidHom
  natural u x := by
    change coord (q.equiv _ (Point.extend u x)) = (coord (q.equiv _ x)).map u
    rw [q.natural,coord_transport]
  realizes := by
    intro T _ _ x
    let z := q.equiv T x
    refine ⟨coord_left z,coord_right z,?_⟩
    intro v
    have e := (acts_iff (coord_diag z) v _).mp (q.action x v)
    have he := congrArg (· * coord z) e
    rw [mul_assoc _ (rev _),coord_left,mul_one] at he
    exact he

def differential (x : G.lie) := (q.model.rep A G.generic).map x.val.lin

theorem multiplicative : Multiplicative G (q.model.rep A G.generic) := by
  refine ⟨(q.model.at_point (1 : G.Point K)).trans (map_one _),?_⟩
  rw [← universal_product]
  let x : G.Point (A ⊗[K] A) := ⟨Algebra.TensorProduct.includeLeft⟩
  let y : G.Point (A ⊗[K] A) := ⟨Algebra.TensorProduct.includeRight⟩
  exact (q.model.at_point (x*y)).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (q.model.at_point x).symm (q.model.at_point y).symm))

theorem differential_sq (x : G.lie) (hx : G.rsq x = 0) : q.differential x ^ 2 = 0 := by
  let b := Pi.basisFun K (Bits n)
  let V := represent b q.multiplicative
  have hd : V.lieMatrix b x = q.differential x := by
    ext i j
    change x.val.lin (V.entry b i j) = x.val.lin _
    exact congrArg x.val.lin (congrArg (fun M : Mat n A => M i j)
      (represent_matrix b q.multiplicative G.generic))
  rw [← hd,← V.lieMatrix_rsq,hx,map_zero]

theorem step_change (x : G.lie) :
    (q.model.rep (DualRing K) (Chart.step x)).map (slope K K) = q.differential x := by
  rw [← q.model.at_point]
  exact Matrix.ext fun _ _ => Residual.dual_slope x _

theorem step_origin (x : G.lie) :
    (q.model.rep (DualRing K) (Chart.step x)).map (origin K K) = 1 := by
  rw [← q.model.natural]
  rw [show Point.extend (origin K K) (Chart.step x) = 1 from Chart.step_res x,map_one]

end Identification

def operator (π : G.Hom (special K n alt)) (x : G.lie) :=
  (natural K n alt).lieMatrix (basis K n alt) (π.tangent x)

theorem operator_step (x : G.lie) :
    toMatrix (π.point (Chart.step x)) = identityPlus (operator π x) := by
  rw [operator,natural_lie,Chart.step,Residual.dual_map,← lieMatrix_dual,
    ← Residual.dual_map (inclusion K n alt)]
  rfl

omit [CharP K 2] in
theorem phi_linear (v : Space n alt R) (u : R →ₗ[K] S) :
    (phi v).map u = phi (u ∘ v) := by
  ext i j
  simp [phi,term,gamma,Matrix.sum_apply,Matrix.one_apply,mul_ite,apply_ite u]

theorem differential_tangent (q : Identification a) (x : G.lie) :
    Vacuum.Tangent (q.differential x) (operator π x) := by
  have hb (i : Index n alt) : q.differential x * phi (Pi.single i 1 : Space n alt K) =
      phi ((operator π x).col i) + phi (Pi.single i 1 : Space n alt K) * q.differential x := by
    let v : Space n alt (DualRing K) := Pi.single i 1
    have e := (q.model.realizes (Chart.step x)).acts v
    rw [operator_step,show v = Pi.single i 1 from rfl,Matrix.mulVec_single_one] at e
    have h := congrArg (fun P : Mat n (DualRing K) => P.map (slope K K)) e
    have ho : origin K K ∘ v = Pi.single i 1 := by ext j; simp [v,Pi.single_apply,apply_ite (origin K K)]
    have hs : slope K K ∘ v = (0 : Space n alt K) := by
      ext j
      simp [v,Pi.single_apply,apply_ite (slope K K),show slope K K 1 = 0 from Chart.vel_one]
    have hn : origin K K ∘ (identityPlus (operator π x)).col i =
        (Pi.single i 1 : Space n alt K) := by
      funext j
      exact (congrArg (fun M : End n alt K => M j i) (origin_identityPlus (K := K) (operator π x))).trans
        (show (1 : End n alt K) j i = (Pi.single i 1 : Space n alt K) j by
          simp [Matrix.one_apply,Pi.single_apply])
    have hm : slope K K ∘ (identityPlus (operator π x)).col i = (operator π x).col i :=
      funext fun j => congrArg (fun M : End n alt K => M j i) (slope_identityPlus (K := K) (operator π x))
    have hp (w : Space n alt (DualRing K)) :
        (phi w).map (origin K K) = phi (origin K K ∘ w) := phi_map w (origin K K).toRingHom
    rw [slope_product,slope_product,q.step_change,q.step_origin,phi_linear,phi_linear,
      hp,hp,show (Pi.single i 1 : Space n alt (DualRing K)) = v from rfl,ho,hs,hm,hn,
      map_zero,one_mul,mul_one,zero_add] at h
    exact h.trans (add_comm _ _)
  intro v
  rw [vector_sum v,← Matrix.mulVecLin_apply,map_sum]
  simp only [map_smul,map_sum,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Finset.mul_sum,
    Finset.sum_mul,mul_smul_comm,smul_mul_assoc,hb,smul_add,Finset.sum_add_distrib]

#print axioms differential_tangent
#print axioms Identification.differential_sq

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
