import PhaseTwo.ManuscriptSpringerRead

/-!
# Successive correction by root subgroups
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] [Fintype ι]
namespace Frame
variable {e : Frame F η ι} {s u : Finset ι} {w v : Patch G ι}

theorem first (e : Frame F η ι) : e.Approx 1 := by
  have he : e.cut 1 = ∅ := by
    ext i
    simp only [cut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact not_lt.mpr (e.positive i)
  refine ⟨1,0,by rw [he]; exact Word.one e,fun x hx => ?_⟩
  rw [atPoint,map_one,inv_one,one_mul]
  exact ⟨hx,fun _ _ hi hj => (Nat.not_lt_of_ge hi hj).elim⟩

theorem Approx.step (h : e.Approx n) (hn : 0 < n) : e.Approx (n+1) := by
  obtain ⟨w,a,hw,ha⟩ := h
  obtain ⟨v,hv⟩ := e.word (e.layer n)
  let y := (Point.extend (MvPolynomial.aeval a) w)⁻¹ * G.generic
  obtain ⟨b,hb⟩ := e.read hn hv y
  let c (i : ι) := if e.degree i < n then a i else b i
  refine ⟨w*v,c,by rw [cut_next]; exact hw.mul hv (e.cut_disjoint n),fun x hx => ?_⟩
  have he : Point.extend x.eval y = (atPoint w (fun i => x.eval (a i)))⁻¹ * x := by
    rw [show y = _ from rfl,map_mul,map_inv,substitute,extend_generic]
  have hu := hb x (he.symm ▸ ha x hx)
  rw [he] at hu
  have h₁ : atPoint w (fun i => x.eval (c i)) = atPoint w (fun i => x.eval (a i)) :=
    hw.support _ _ (fun i hi => by rw [show c i = _ from ite_eq_left (Finset.mem_filter.mp hi).2])
  have h₂ : atPoint v (fun i => x.eval (c i)) = atPoint v (fun i => x.eval (b i)) :=
    hv.support _ _ (fun i hi => by rw [show c i = _ from
      ite_eq_right (not_lt_of_ge (Finset.mem_filter.mp hi).2.ge)])
  have ht (t : ι → K) : atPoint (w*v) t = atPoint w t * atPoint v t := map_mul _ _ _
  rwa [ht,h₁,h₂,mul_inv_rev,mul_assoc]

end Frame

end
end PhaseTwo.ManuscriptSpringer
