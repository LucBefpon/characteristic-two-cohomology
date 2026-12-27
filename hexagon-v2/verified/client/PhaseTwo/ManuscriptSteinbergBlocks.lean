import PhaseTwo.ManuscriptSteinbergProduct

/-! # Dominant weight blocks along the simultaneous section -/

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

def scale (a : F.P) (z : Fin F.rank → R) (k : Fin F.rank) : R :=
  if 0 ≤ D.pairingAt a k then z k ^ D.exp a k else 0

omit [Algebra K R] in
theorem scale_fundamental (z : Fin F.rank → R) (i : Fin F.rank) :
    (∏ k, D.scale (D.ω i) z k) = z i := by
  rw [Finset.prod_eq_single i]
  · simp [scale,exp,pairingAt,D.pairing]
  · intro j _ hj
    simp [scale,exp,pairingAt,D.pairing,hj]
  · exact fun hx => (hx (Finset.mem_univ _)).elim

omit [Algebra K R] in
theorem scale_zero {a : F.P} (ha : ¬D.Positive a) (z : Fin F.rank → R) :
    (∏ k, D.scale a z k) = 0 := by
  obtain ⟨k,hk⟩ := not_forall.mp ha
  exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

variable [Infinite K] (V : Highest F)

theorem block {l : List (Fin F.rank)} (hl : l.Nodup) (z : Fin F.rank → K)
    (i j : V.I) (he : V.wt i = V.wt j) :
    V.mat (D.word l z) i j = (∏ k ∈ l.toFinset, D.scale (V.wt j) z k) *
      V.mat (D.word l 1) i j := by
  induction l generalizing i with
  | nil => simp [word_nil]
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp hl
    rw [word_cons,word_cons,map_mul,map_mul,Matrix.mul_apply,Matrix.mul_apply,
      List.toFinset_cons,Finset.prod_insert (by simpa using hk),Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : V.wt b = V.wt j
    · rw [D.factor_block V k i b _ (he.trans hb.symm),ih hl b hb,hb,Pi.one_apply]
      unfold scale
      ring
    have hz : V.mat (D.factor k (z k)) i b * V.mat (D.word l z) b j = 0 := by
      by_contra hn
      exact hb (D.unchanged V hk z he hn)
    have ho : V.mat (D.factor k ((1 : Fin F.rank → K) k)) i b *
        V.mat (D.word l 1) b j = 0 := by
      by_contra hn
      exact hb (D.unchanged V hk 1 he hn)
    rw [hz,ho,mul_zero]

/-- A fixed order is sufficient. -/
def cells (D : System d) (z : Fin F.rank → K) : G.Point K :=
  D.word (List.finRange F.rank) z

theorem weight_block (z : Fin F.rank → K) (j : V.I) :
    V.mat (D.cells z) j j = (∏ k, D.scale (V.wt j) z k) *
      V.mat (D.cells 1) j j := by
  have h : (List.finRange F.rank).toFinset = Finset.univ := by ext; simp
  unfold cells
  rw [D.block V (List.nodup_finRange _) z j j rfl,h]

theorem cells_top (h : V.IsTop d) : V.mat (D.cells 1) V.top V.top = 1 :=
  D.word_top V h (List.nodup_finRange _)


end System

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
