import PhaseTwo.ManuscriptPicardProfile
import PhaseTwo.ManuscriptOrbitTranslationConductor
import CharTwo.VertexHaarParity

/-!
# Evaluation after a torus lift

Right torus weights on the coordinate ring retain their character
identity over arbitrary test algebras. A stabilizer coefficient
evaluated at a ground-field point can be computed before slicing.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.Cartier

theorem ground_slice (j : D.Hom Y) (μ : B →ₗ[K] K) (g : Y.Point K) (a : A) :
    g.eval (project j μ a) = μ ((base B g * j.point D.generic).eval a) := by
  let p := productMap (AlgHom.id K B) (base B g).eval
  have hp (t : B ⊗[K] A) : g.eval (slice μ t) = μ (p t) := by
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => rw [map_add,map_add,ht,hs,map_add,map_add]
    | tmul b c =>
      rw [slice_tmul,map_smul,show p = _ from rfl,productMap_apply_tmul,AlgHom.id_apply]
      change _ = μ (b * algebraMap K B (g.eval c))
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  have hl : Point.extend p (leftPoint D A) = D.generic := by
    apply Point.ext
    apply AlgHom.ext
    intro b
    change p (b ⊗ₜ[K] (1 : A)) = b
    rw [show p = _ from rfl,productMap_apply_tmul,map_one,mul_one]
    rfl
  have hr : Point.extend p (rightPoint B Y.generic) = base B g := by
    apply Point.ext
    apply AlgHom.ext
    intro c
    change p ((1 : B) ⊗ₜ[K] c) = _
    rw [show p = _ from rfl,productMap_apply_tmul,map_one,one_mul]
  have hj : Point.extend p (j.point (leftPoint D A)) = j.point D.generic :=
    congrArg j.point hl
  rw [project,LinearMap.comp_apply,AlgHom.toLinearMap_apply,hp]
  change μ ((Point.extend p (rightPoint B Y.generic * j.point (leftPoint D A))).eval a) = _
  rw [map_mul,hr,hj]

variable [IsAlgClosed K]

theorem torus_eval {a : A} {i : F.P} (ha : Cartier.Eigen F i a)
    (g : Y.Point K) (v : Fin F.rank → Rˣ) :
    (base R g * F.T.splitMap.hom R v).eval a =
      (ringCharacter i v : R) * algebraMap K R (g.eval a) := by
  have h : F.T.splitMap.pull (Arc.leftPull g⁻¹ a) = AddMonoidAlgebra.single i (g.eval a) := by
    apply SplitMap.laurent_ext
    intro t
    rw [← F.T.splitMap.hom_eval,F.T.splitMap_ground,SplitMap.eval_single,
      ← Y.regularL_apply,← Y.regular_apply,Y.regular_left,inv_inv,← Y.regular_right,
      ha t,Y.regular_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  have he := left_eval g⁻¹ (F.T.splitMap.hom R v) a
  rw [base_inv,inv_inv] at he
  rw [← he,F.T.splitMap.hom_eval,h,SplitMap.eval_single,Algebra.smul_def,mul_comm]
  rfl

variable [CharP K 2] [Algebra.FiniteType K A] {redY : Y.Reductive} {y : Null Y}

theorem same_orbit {a : A} (ha : a ∈ orbit_normal redY y) {g h : Y.Point R}
    (he : conjugated (expPoint redY y).val g = conjugated (expPoint redY y).val h) :
    g.eval a = h.eval a := by
  have hh : h⁻¹*g * base R (expPoint redY y).val = base R (expPoint redY y).val * (h⁻¹*g) := by
    calc
      _ = h⁻¹ * conjugated (expPoint redY y).val g * g := by unfold conjugated; group
      _ = _ := by rw [he]; unfold conjugated; group
  have he' := (invariant redY y a).mp ha R _ hh h
  rwa [mul_inv_cancel_left] at he'

theorem project_mem {j : D.Hom Y} (h : Central j (expPoint redY y).val)
    {a : A} (ha : a ∈ orbit_normal redY y) (μ : B →ₗ[K] K) :
    project j μ a ∈ orbit_normal redY y := by
  refine (invariant redY y _).mpr ?_
  intro R _ _ v hv g
  rw [project_eval,project_eval]
  apply congrArg (slice μ)
  apply same_orbit ha
  rw [h.translate,h.translate,rightPoint,rightPoint,← conjugated_extend,← conjugated_extend]
  have he : conjugated (expPoint redY y).val (g*v) =
      conjugated (expPoint redY y).val g := by
    unfold conjugated
    rw [mul_assoc g v,hv]
    group
  rw [he]

end PhaseTwo.ManuscriptPicard
