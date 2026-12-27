import PhaseTwo.ManuscriptSteinbergMultiple

/-! # Subtracting adjacent principal weights represents every character on the big cell rationally -/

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

open CharTwo.Symbol
namespace BigCell

variable [Infinite K]

theorem ratio (g : Geometry d) (a : F.P) : ∃ b, Realizes d (a + b) ∧ Realizes d b := by
  obtain ⟨V,i,hi⟩ := carries g.separating d a
  let S := Finset.univ.filter fun j => d.height a < d.height (V.wt j)
  have hed (x y : V.I) (b : F.P) (hb : b ∈ d.roots)
      (n : ℤ) (hn : 0 < n) (he : V.wt x = V.wt y + n • b)
      (hy : d.height a ≤ d.height (V.wt y)) : x ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [he,d.height_add]
    have hp : 0 < d.height (n • b) := by
      rw [height,Lattice.smul_pair]
      exact mul_pos hn (g.support.positive b hb)
    exact hy.trans_lt (lt_add_of_pos_right _ hp)
  have hs : V.IsCut S d :=
    fun b hb x y hy n hn he => hed x y b hb n hn he (Finset.mem_filter.mp hy).2.le
  have ht : V.IsCut (insert i S) d := by
    intro b hb x y hy n hn he
    apply Finset.mem_insert_of_mem
    refine hed x y b hb n hn he ?_
    rcases Finset.mem_insert.mp hy with rfl|h
    · rw [hi]
    · exact (Finset.mem_filter.mp h).2.le
  have hne : i ∉ S := fun h => (Finset.mem_filter.mp h).2.ne (congrArg d.height hi.symm)
  refine ⟨_,?_,V.realize S hs⟩
  have h := V.realize _ ht
  rwa [Highest.mass,Finset.sum_insert hne,hi] at h


end BigCell

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
