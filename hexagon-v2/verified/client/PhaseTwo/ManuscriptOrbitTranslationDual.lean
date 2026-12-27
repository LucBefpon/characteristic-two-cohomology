import PhaseTwo.ManuscriptOrbitTranslationNormal

/-!
# A dual family from the ambient coproduct

At the two lifted orbit points, the product of the first with the
inverse of the second is the central translation. Consequently the
coproduct of a lift of the sum of its characters produces a finite
dual family for the projected coefficient map.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] {j : D.Hom Y}
    {red : Y.Reductive} {y : Null Y}
    (h : Central j (expPoint red y).val)
include h

theorem Central.coproduct (a : A) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → orbit_normal red y),
      ∑ i, co j (u i).val * (1 ⊗ₜ[K] (v i).val) =
        (shift j (expPoint red y).val).eval a ⊗ₜ[K] 1 := by
  let n := (expPoint red y).val
  let g := rightPoint B Y.generic
  let d := leftPoint D A
  let t := conjugated n (g * j.point d)
  let s := (conjugated n g)⁻¹
  have ht (b : A) : t.eval b = co j (fromOrbit red y b) :=
    (fromOrbit_eval red y (g * j.point d) b).symm
  have hs (b : A) : s.eval b = 1 ⊗ₜ[K] fromOrbit red y (Y.σ b) := by
    rw [show s = _ from rfl,Point.inv_eval,← fromOrbit_eval red y g]
    rfl
  have he : t*s = Point.extend d.eval (shift j n) := by
    change conjugated (expPoint red y).val (g * j.point d) *
      (conjugated (expPoint red y).val g)⁻¹ = _
    rw [h.translate,mul_inv_cancel_right]
  obtain ⟨p,hp⟩ := TensorProduct.exists_finset (Y.Δ a)
  let u : A × A → orbit_normal red y := fun i => ⟨_,fromOrbit_mem red y i.1⟩
  let v : A × A → orbit_normal red y := fun i => ⟨_,fromOrbit_mem red y (Y.σ i.2)⟩
  refine ⟨↥p,inferInstance,fun i => u i.val,fun i => v i.val,?_⟩
  refine (Finset.sum_attach p (fun i => co j (u i).val * (1 ⊗ₜ[K] (v i).val))).trans ?_
  change _ = (Point.extend d.eval (shift j n)).eval a
  rw [← he,Point.mul_eval,hp,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [productMap_apply_tmul,ht,hs]

theorem Central.dual (m : Average D (shift j (expPoint red y).val)) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → orbit_normal red y),
      ∀ a : orbit_normal red y, ∑ i, project j m.μ ((u i).val * a.val) * (v i).val = a.val := by
  obtain ⟨I,fi,u,v,he⟩ := h.coproduct m.norm
  refine ⟨I,fi,u,v,fun a => ?_⟩
  refine Eq.trans ?_ (h.identity m a.property)
  change _ = slice (against m.μ ((shift j (expPoint red y).val).eval m.norm)) (co j a.val)
  rw [slice_against,← he,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm,← map_mul,sliced_mul]
  rfl

end PhaseTwo.ManuscriptOrbit.Translation
