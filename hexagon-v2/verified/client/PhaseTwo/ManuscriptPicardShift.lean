import PhaseTwo.ManuscriptPicardDiagonalMap
import PhaseTwo.RepDTorusLift

/-!
# Torus shifts of orbit derivatives over every test algebra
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

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
variable [IsAlgClosed K] {f : R →ₐ[K] A} {i j : F.P} {a b : A}

def fixedBy (h : Y.Point B) : Submodule K A where
  carrier := {x | ∀ g : Y.Point B, (g*h).eval x = g.eval x}
  zero_mem' := fun g => by rw [map_zero,map_zero]
  add_mem' := fun {_ _} hx hy g => by rw [map_add,map_add,hx,hy]
  smul_mem' := fun r _ hx g => by rw [map_smul,hx,map_smul]

omit [IsAlgClosed K] in
theorem eval_right (g : Y.Point B) (t : Y.Point K) (a : A) :
    g.eval (Y.regularR t a) = (g*base B t).eval a := by
  change (Point.extend g.eval (Y.generic * base A t)).eval a = _
  rw [map_mul,extend_base]
  rfl

variable {t : Fin F.rank → Bˣ}

theorem projection_fixed (d : F.Data) (ha : a ∈ fixedBy (F.T.splitMap.hom B t)) (i : F.P) :
    d.rightSplit.proj i a ∈ fixedBy (F.T.splitMap.hom B t) := by
  apply d.rightSplit.proj_mem _ ha
  rintro _ ⟨u,rfl⟩ x hx g
  have he := commutes_of_torus (T := F.T) (x := F.T.splitMap.hom B t) ⟨t,rfl⟩ u
  rw [eval_right,eval_right,mul_assoc,he,← mul_assoc,hx]

theorem scale_fixed (d : F.Data) (l : F.P → K) (ha : a ∈ fixedBy (F.T.splitMap.hom B t)) :
    scale d l a ∈ fixedBy (F.T.splitMap.hom B t) := by
  apply Submodule.sum_mem
  intro i _
  exact (fixedBy _).smul_mem _ (projection_fixed d ha i)

theorem field_weight (sep : Y.separating) (d : F.Data) (ha : a ∈ fixedBy (F.T.splitMap.hom B t))
    {v : Y.lie} (hv : F.T.Weight i v) (g : Y.Point K) :
    (base B g * F.T.splitMap.hom B t).eval (Cartier.field Y v a) =
      (ringCharacter i t : B) * algebraMap K B (g.eval (Cartier.field Y v a)) := by
  rw [← d.rightSplit.sum_proj a,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [torus_eval ((d.right_eig j a).field_shift hv),ringCharacter_add,Units.val_mul,mul_comm
    (ringCharacter j t : B),mul_assoc]
  have hx : (ringCharacter j t : B) = 1 ∨ d.rightSplit.proj j a = 0 := by
    by_cases hz : d.rightSplit.proj j a = 0
    · exact Or.inr hz
    left
    obtain ⟨u,hu⟩ : ∃ u : Y.Point K, u.eval (d.rightSplit.proj j a) ≠ 0 := by
      by_contra! h₀
      apply hz
      apply sep
      intro u
      rw [h₀,map_zero]
    have ht := projection_fixed d ha j (base B u)
    rw [torus_eval (d.right_eig j a)] at ht
    change _ = algebraMap K B (u.eval (d.rightSplit.proj j a)) at ht
    exact (isUnit_iff_ne_zero.mpr hu).map (algebraMap K B) |>.mul_right_cancel
      (ht.trans (one_mul _).symm)
  rcases hx with hx|hx
  · rw [hx,one_mul]
  rw [hx,map_zero,map_zero,map_zero,mul_zero]

end Toral
end PhaseTwo.ManuscriptPicard
