import AstraSprint.SL4Frame
import Extension2C.ParabolicNonzeroWeights

/-! A short-root triangle for every flag realizing the G₂ Cartan matrix. -/
namespace CharTwo.AstraSprint.SL4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open DegreeTable G2SL4 Extension.WeylInvolutions

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

/-- The roots ±aᵢ and aᵢ−aⱼ cover the signed system. The exclusions imply
the off-diagonal vanishing needed for the short-root bracket relations. -/
structure ShortRoots (d : F.Data) where
  a : I → F.P
  mem : ∀ i, a i ∈ d.signedRoots
  pair : ∀ i j, i ≠ j → Lattice.pair (a i) (signedCoroot d (a j)) = -1
  diff : ∀ i j, i ≠ j → a i - a j ∈ d.signedRoots
  avoid : ∀ i j k, i ≠ j → k ≠ j →
    a i - a j + a k ≠ 0 ∧ a i - a j + a k ∉ d.signedRoots
  cover : ∀ r ∈ d.signedRoots, (∃ i, r = a i) ∨ (∃ i, r = -a i) ∨
    (∃ i j, i ≠ j ∧ r = a i - a j)

namespace ShortRoots

def opposite (D : ShortRoots d) (hs : d.Signed) : ShortRoots d where
  a i := -D.a i
  mem i := d.signed_neg (D.mem i)
  pair i j h := by rw [signedCoroot_neg hs (D.mem j), Lattice.neg_pair, pair_neg,
    neg_neg, D.pair i j h]
  diff i j h := by rw [neg_sub_neg]; exact D.diff j i h.symm
  avoid i j k h g := by
    have he : -D.a i - -D.a j + -D.a k = -(D.a i - D.a j + D.a k) := by abel
    obtain ⟨hn, hm⟩ := D.avoid i j k h g
    rw [he]
    exact ⟨neg_ne_zero.mpr hn, fun ha => hm (by simpa only [neg_neg] using d.signed_neg ha)⟩
  cover r hr := by
    rcases D.cover r hr with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i,j,hij,hr⟩
    · exact .inr (.inl ⟨i, by rwa [neg_neg]⟩)
    · exact .inl ⟨i, hi⟩
    · exact .inr (.inr ⟨j,i,hij.symm, by rwa [neg_sub_neg]⟩)

def v (i : I) : Fin 2 → ℤ := g2Weight i.castSucc

def dual : I → Fin 2 → ℤ := ![![1,0], ![1,3], ![-2,-3]]

private theorem pos : ∀ i : I,
    (v i ∈ typeG2.posRoots ∧ ∀ k, typeG2.coroot (v i) k = dual i k) ∨
    (-v i ∈ typeG2.posRoots ∧ ∀ k, -typeG2.coroot (-v i) k = dual i k) := by
  decide +kernel

private theorem pairing : ∀ i j : I, i ≠ j → cartanPair typeG2.C (v i) (dual j) = -1 := by
  decide +kernel

private theorem difference : ∀ i j : I, i ≠ j →
    (v i - v j ∈ typeG2.posRoots ∨ -(v i - v j) ∈ typeG2.posRoots) := by
  decide +kernel

private theorem excluded : ∀ i j k : I, i ≠ j → k ≠ j →
    (v i - v j + v k) ≠ 0 ∧ (v i - v j + v k) ∉ typeG2.posRoots ∧
    -(v i - v j + v k) ∉ typeG2.posRoots := by
  decide +kernel

private theorem covered : ∀ k : Fin 6,
    (∃ i, g2PosRoot k = v i) ∨ (∃ i, g2PosRoot k = -v i) ∨
    (∃ i j, i ≠ j ∧ g2PosRoot k = v i - v j) := by
  decide +kernel

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  (red : G.Reductive) (ht : HasType d typeG2)
include red ht

theorem mem_iff (z : Fin 2 → ℤ) :
    ht.rootMap z ∈ d.signedRoots ↔ z ∈ typeG2.posRoots ∨ -z ∈ typeG2.posRoots := by
  have h (w : Fin 2 → ℤ) : ht.rootMap w ∈ d.roots ↔ w ∈ typeG2.posRoots := by
    rw [ht.mem_roots_iff red]
    constructor
    · rintro ⟨x, hx, he⟩
      rwa [← ht.rootMap_injective he]
    · exact fun hw => ⟨w, hw, rfl⟩
  rw [d.mem_signedRoots, ← map_neg, h, h]

theorem signed_coroot (i : I) :
    signedCoroot d (ht.rootMap (v i)) = ht.corootMap (dual i) := by
  rcases pos i with ⟨h, c⟩ | ⟨h, c⟩
  · obtain ⟨hr,hc⟩ := ht.rootMap_mem_and_coroot red h
    rw [signedCoroot_of_mem_roots d hr, hc, funext c]
  · obtain ⟨hr,hc⟩ := ht.rootMap_mem_and_coroot red h
    have hn : -ht.rootMap (v i) ∈ d.roots := by rwa [← map_neg]
    rw [signedCoroot_of_neg_mem_roots (d.index_geometry red).1.signed hn, ← map_neg,
      hc, ← map_neg]
    exact congrArg ht.corootMap (funext c)

theorem positive_cover (r : F.P) (hr : r ∈ d.roots) :
    (∃ i, r = ht.rootMap (v i)) ∨ (∃ i, r = -ht.rootMap (v i)) ∨
    (∃ i j, i ≠ j ∧ r = ht.rootMap (v i) - ht.rootMap (v j)) := by
  obtain ⟨z, hz, rfl⟩ := (ht.mem_roots_iff red r).mp hr
  rw [← g2PosRoot_surj] at hz
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  rcases covered k with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i,j,hij,he⟩
  · exact .inl ⟨i, by rw [hi]⟩
  · exact .inr (.inl ⟨i, by rw [hi, map_neg]⟩)
  · exact .inr (.inr ⟨i,j,hij,by rw [he, map_sub]⟩)

def ofG2 : ShortRoots d where
  a i := ht.rootMap (v i)
  mem i := (mem_iff red ht _).mpr ((pos i).imp And.left And.left)
  pair i j h := by rw [signed_coroot red ht, ht.pair_rootMap_corootMap, pairing i j h]
  diff i j h := by rw [← map_sub, mem_iff red ht]; exact difference i j h
  avoid i j k h g := by
    obtain ⟨hn, hp, hm⟩ := excluded i j k h g
    rw [← map_sub, ← map_add, mem_iff red ht]
    exact ⟨(map_ne_zero_iff _ ht.rootMap_injective).mpr hn, not_or.mpr ⟨hp, hm⟩⟩
  cover r hr := by
    rcases (d.mem_signedRoots r).mp hr with h | h
    · exact positive_cover red ht r h
    · rcases positive_cover red ht _ h with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i,j,hij,he⟩
      · exact .inr (.inl ⟨i, by rw [← hi, neg_neg]⟩)
      · exact .inl ⟨i, neg_injective hi⟩
      · exact .inr (.inr ⟨j,i,hij.symm,by rw [← neg_sub, ← he, neg_neg]⟩)

end ShortRoots
end
end CharTwo.AstraSprint.SL4
