import PhaseTwo.ManuscriptSteinbergLeading

/-! # Independence of the simple roots forces each intermediate weight to be unchanged -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

namespace System
variable (D : System d)

def word (l : List (Fin F.rank)) (z : Fin F.rank → K) : G.Point K :=
  (l.map (fun k => D.factor k (z k))).prod

theorem word_nil (z : Fin F.rank → K) : D.word [] z = 1 := rfl
theorem word_cons (k : Fin F.rank) (l : List (Fin F.rank)) (z : Fin F.rank → K) :
    D.word (k :: l) z = D.factor k (z k) * D.word l z := rfl

variable [Infinite K] (V : Highest F)

theorem support (l : List (Fin F.rank)) (z : Fin F.rank → K) (i j : V.I)
    (h : V.mat (D.word l z) i j ≠ 0) :
    V.wt i - V.wt j ∈ Submodule.span ℤ (D.α '' {k | k ∈ l}) := by
  induction l generalizing i with
  | nil =>
    rw [word_nil,map_one,Matrix.one_apply] at h
    have he : i = j := by_contra fun he => h (ite_eq_right he)
    rw [he,sub_self]
    exact Submodule.zero_mem _
  | cons k l ih =>
    rw [word_cons,map_mul,Matrix.mul_apply] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hb
    obtain ⟨c,hc⟩ := D.factor_weight V k i b (z k) hx
    rw [← sub_add_sub_cancel (V.wt i) (V.wt b) (V.wt j),hc]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,List.mem_cons_self,rfl⟩)
    · exact Submodule.span_mono (Set.image_mono (fun _ hm => List.mem_cons_of_mem _ hm))
        (ih b hy)

theorem unchanged {k : Fin F.rank} {l : List (Fin F.rank)} (hk : k ∉ l)
    (z : Fin F.rank → K) {i b j : V.I} (he : V.wt i = V.wt j)
    (hne : V.mat (D.factor k (z k)) i b * V.mat (D.word l z) b j ≠ 0) :
    V.wt b = V.wt j := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨c,hc⟩ := D.factor_weight V k i b (z k) hx
  have hd : Disjoint ({k} : Set (Fin F.rank)) {u | u ∈ l} := by simpa
  apply sub_eq_zero.mp
  refine Submodule.disjoint_def.mp (D.indep.disjoint_span_image hd) _
    ?_ (D.support V l z b j hy)
  rw [← he,← neg_sub (V.wt i) (V.wt b),hc]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl,rfl⟩))

theorem word_top (h : V.IsTop d) {l : List (Fin F.rank)} (hl : l.Nodup) :
    V.mat (D.word l 1) V.top V.top = 1 := by
  induction l with
  | nil => rw [word_nil,map_one,Matrix.one_apply_eq]
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp hl
    rw [word_cons,map_mul,Matrix.mul_apply,Finset.sum_eq_single V.top]
    · rw [Pi.one_apply,h.leading,ih hl,one_mul]
    · intro b _ hb
      by_contra hn
      exact hb (h.unique (D.unchanged V hk 1 rfl hn))
    · exact fun hx => (hx (Finset.mem_univ _)).elim


end System

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
