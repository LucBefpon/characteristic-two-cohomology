import CharTwo.SymbolIntegralStage
import CharTwo.SymbolRationalPW

/-!
# Ordinary rows and the square sum

The ordinary two-sided stage is bounded above by a sum of products
of dimensions for opposite labels. These products are in turn bounded
by the sum of squares, because opposition permutes each finite row.
This argument avoids assuming duality of the induced modules.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def ordinaryBlock (m : ℕ) : Finset F.P := (Finset.range m).biUnion d.ordinaryRow

theorem mem_ordinaryBlock {m : ℕ} {i : F.P} :
    i ∈ d.ordinaryBlock m ↔ d.Dominant i ∧ d.properHeight i < m := by
  simp only [ordinaryBlock,Finset.mem_biUnion,Finset.mem_range,d.mem_ordinaryRow]
  constructor
  · rintro ⟨n,hn,hi,he⟩
    exact ⟨hi,by omega⟩
  · rintro ⟨hi,he⟩
    have := hi.nonneg_proper
    exact ⟨(d.properHeight i).toNat,by omega,hi,by omega⟩

theorem row_disjoint (m : ℕ) :
    (↑(Finset.range m) : Set ℕ).PairwiseDisjoint d.ordinaryRow := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hij (Nat.cast_injective (((d.mem_ordinaryRow.mp ha).2.symm).trans
    (d.mem_ordinaryRow.mp hb).2))

abbrev inducedRank (i : F.P) : ℕ := Module.finrank K (G.Induced d.weights i)

variable {d} (w : d.Representative) (h : d.Opposes) (e : d.Expansion)
include w h e

theorem ordinary_star_sum (m : ℕ) (f : F.P → ℕ) :
    ∑ i ∈ d.ordinaryRow m, f (-d.w₀ i) = ∑ i ∈ d.ordinaryRow m, f i := by
  have hs (i : F.P) (hi : i ∈ d.ordinaryRow m) : -d.w₀ i ∈ d.ordinaryRow m := by
    obtain ⟨hd,he⟩ := d.mem_ordinaryRow.mp hi
    exact d.mem_ordinaryRow.mpr ⟨h.dominant w hd,(e.proper_star (h.reverses w) i).trans he⟩
  have hi (i : F.P) : -d.w₀ (-d.w₀ i) = i := by rw [map_neg,w.involution,neg_neg]
  apply Finset.sum_bij (fun i _ => -d.w₀ i) hs
  · intro i _ j _ he
    rw [← hi i,he,hi]
  · exact fun i hi' => ⟨-d.w₀ i,hs i hi',hi i⟩
  · exact fun _ _ => rfl

theorem ordinary_square_row (m : ℕ) :
    d.ordinarySize m ≤ ∑ i ∈ d.ordinaryRow m, d.inducedRank i * d.inducedRank i := by
  have ht : 2 * d.ordinarySize m ≤ ∑ i ∈ d.ordinaryRow m,
      (d.inducedRank i * d.inducedRank i + d.inducedRank (-d.w₀ i) * d.inducedRank (-d.w₀ i)) := by
    unfold ordinarySize
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [mul_assoc,pow_two] using two_mul_le_add_sq (d.inducedRank i) (d.inducedRank (-d.w₀ i))
  rw [Finset.sum_add_distrib,ordinary_star_sum w h e m (fun i => d.inducedRank i * d.inducedRank i)] at ht
  omega

theorem ordinary_square (m : ℕ) :
    ∑ n ∈ Finset.range m, d.ordinarySize n ≤
      ∑ i : d.ordinaryBlock m, d.inducedRank i.val * d.inducedRank i.val := by
  rw [← Finset.sum_subtype (d.ordinaryBlock m) (fun _ => Iff.rfl)
    (fun i => d.inducedRank i * d.inducedRank i),ordinaryBlock,Finset.sum_biUnion (d.row_disjoint m)]
  exact Finset.sum_le_sum fun i _ => ordinary_square_row w h e i

end
end CharTwo.AffineGroup.Flag.Data
