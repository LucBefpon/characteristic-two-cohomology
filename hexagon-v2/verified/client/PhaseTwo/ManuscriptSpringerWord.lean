import PhaseTwo.ManuscriptSpringerFrame

/-!
# Assembling disjoint collections of root parameters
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

theorem Word.mul (h : e.Word s w) (k : e.Word u v) (hd : Disjoint s u) :
    e.Word (s ∪ u) (w*v) := by
  have he (t : ι → K) : atPoint (w*v) t = atPoint w t * atPoint v t := map_mul _ _ _
  constructor
  · intro t t' hh
    rw [he,he,h.support t t' (fun i hi => hh i (Finset.mem_union_left _ hi)),
      k.support t t' (fun i hi => hh i (Finset.mem_union_right _ hi))]
  · intro θ t ht
    rw [he]
    exact (F.T.rising θ).mul_mem (h.positive θ t (fun i hi => ht i (Finset.mem_union_left _ hi)))
      (k.positive θ t (fun i hi => ht i (Finset.mem_union_right _ hi)))
  · intro z t
    rw [he,he,←h.action z t,←k.action z t]
    simp only [mul_assoc,inv_mul_cancel_left]
  intro n hn hh t
  have hd' : Disjoint (s.filter (fun i => e.degree i = n)) (u.filter (fun i => e.degree i = n)) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [he, initialVector,Finset.filter_union,Finset.sum_union hd']
  exact (h.starts _ hn (fun i hi => hh i (Finset.mem_union_left _ hi)) t).mul
    (k.starts _ hn (fun i hi => hh i (Finset.mem_union_right _ hi)) t) hn

theorem Word.one (e : Frame F η ι) : e.Word ∅ 1 := by
  have he (t : ι → K) : atPoint (1 : Patch G ι) t = 1 := map_one _
  constructor
  · intro t t' _
    rw [he,he]
  · intro θ t _
    rw [he]
    exact (F.T.rising _).one_mem
  · intro z t
    rw [he,he,mul_one,mul_inv_cancel]
  intro n hn _ t
  simpa only [he,initialVector,Finset.filter_empty,Finset.sum_empty] using Profile.one F η hn

theorem slot (e : Frame F η ι) (i : ι) : ∃ z : Patch G ι, e.Word {i} z := by
  let z : Patch G ι := Point.extend (Polynomial.aeval (MvPolynomial.X i)) (e.q i).path
  have he (t : ι → K) : atPoint z t = (e.q i).u (t i) := by
    rw [atPoint,show z = _ from rfl,root_apply,MvPolynomial.aeval_X]
  refine ⟨z,?_,?_,?_,?_⟩
  · intro t t' ht
    rw [he,he,ht i (Finset.mem_singleton_self _)]
  · intro θ t ht
    rw [he]
    by_cases h : t i = 0
    · rw [h,(e.q i).zero]
      exact (F.T.rising θ).one_mem
    exact root_mem _ (ht i (Finset.mem_singleton_self _) h) _
  · intro t w
    rw [he,he,(e.q i).scales]
  intro n hn hm t
  rw [he,initialVector]
  have hp := root_profile (e.q i) (e.degree_eq i) (e.positive i) (t i)
  rcases (hm i (Finset.mem_singleton_self _)).eq_or_lt with hh|hh
  · subst n
    rw [Finset.filter_singleton,ite_eq_left rfl,Finset.sum_singleton]
    exact hp
  rw [Finset.filter_singleton,ite_eq_right hh.ne',Finset.sum_empty]
  exact hp.earlier hh hn

theorem word (e : Frame F η ι) (s : Finset ι) : ∃ w, e.Word s w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.one e⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := e.slot i
    rw [← Finset.singleton_union]
    exact ⟨_,hw.mul hv (Finset.disjoint_singleton_left.mpr hi)⟩

end Frame

end
end PhaseTwo.ManuscriptSpringer
