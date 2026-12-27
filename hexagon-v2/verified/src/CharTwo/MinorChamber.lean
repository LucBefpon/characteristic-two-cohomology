import CharTwo.CartanDirections

/-!
# Determinant weights on the faces of the dominant cone

For a dominant character take the sum of roots on which its coroot
pairing is strictly positive. This sum lies on the same face. The
proof uses only reflection symmetry and the invariant positive form.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  {a b i : F.P}

def radicalRoots (i : F.P) := d.roots.filter (fun b => 0 < d.metric b i)

def determinantWeight (i : F.P) : F.P := ∑ b ∈ d.radicalRoots i, b

theorem metric_zero (x : F.P) : d.metric 0 x = 0 := by
  simp [metric]

theorem metric_add (x y z : F.P) : d.metric (x+y) z = d.metric x z + d.metric y z := by
  simp only [metric,map_add,add_pair,Finset.sum_add_distrib]

theorem metric_pos_iff (ha : a ∈ d.roots) (i : F.P) :
    0 < d.metric a i ↔ 0 < Lattice.pair i (d.coroot a) := by
  conv_rhs => rw [← mul_pos_iff_of_pos_right (d.metric_pos ((d.positive _).mp ha).1), d.metric_pair ha]
  rw [d.metric_symm a]
  omega

theorem metric_of_dominant (hi : d.Dominant i) (ha : a ∈ d.roots) : 0 ≤ d.metric a i := by
  have hm := mul_nonneg (hi a ha) (d.metric_nonneg a)
  rw [d.metric_pair ha,d.metric_symm a] at *
  omega

theorem mem_radicalRoots : b ∈ d.radicalRoots i ↔ b ∈ d.roots ∧ 0 < Lattice.pair i (d.coroot b) := by
  rw [radicalRoots,Finset.mem_filter]
  exact and_congr_right fun hb => d.metric_pos_iff hb _

theorem radical_metric (hb : b ∈ d.radicalRoots i) : 0 < d.metric b i :=
  (Finset.mem_filter.mp hb).2

theorem radical_subset (i : F.P) : d.radicalRoots i ⊆ d.roots := Finset.filter_subset _ _

variable {d}

namespace Signed
variable (h : d.Signed) (hi : d.Dominant i)
include h hi

omit h in
theorem member_of_metric (ha : a ∈ d.roots ∨ -a ∈ d.roots) (hm : 0 < d.metric a i) :
    a ∈ d.radicalRoots i := by
  apply Finset.mem_filter.mpr
  refine ⟨ha.resolve_right (fun hn => ?_),hm⟩
  have hh := d.metric_of_dominant hi hn
  rw [d.metric_neg] at hh
  omega

theorem reflect_member (ha : a ∈ d.roots) (hb : b ∈ d.radicalRoots i)
    (h₀ : Lattice.pair b (d.coroot a) ≤ 0 ∨ d.metric a i = 0) :
    d.rootReflection a b ∈ d.radicalRoots i := by
  apply member_of_metric hi (h _ ha _ (d.radical_subset i hb))
  rw [d.reflection_apply,d.metric_sub,d.metric_smul]
  have hp := d.radical_metric hb
  rcases h₀ with h₀|h₀
  · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg h₀ (d.metric_of_dominant hi ha)).trans_lt hp)
  rw [h₀,mul_zero,sub_zero]
  exact hp

theorem orient_member (ha : a ∈ d.roots) (hb : b ∈ d.radicalRoots i)
    (h₀ : Lattice.pair b (d.coroot a) ≤ 0) : d.orient a b ∈ d.radicalRoots i := by
  have hm := h.reflect_member hi ha hb (.inl h₀)
  rwa [orient,ite_eq_left (d.radical_subset i hm)]

theorem determinant_pos (ha : a ∈ d.radicalRoots i) :
    0 < Lattice.pair (d.determinantWeight i) (d.coroot a) := by
  have har := d.radical_subset i ha
  rw [determinantWeight,sum_pair]
  have hh : ∑ b ∈ d.radicalRoots i, Lattice.pair b (d.coroot a) =
      ∑ b ∈ d.roots, if b ∈ d.radicalRoots i then Lattice.pair b (d.coroot a) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (d.radical_subset _)) |>.symm
  rw [hh]
  refine h.sum_pos har _ (fun b hb => ?_) ?_
  · by_cases hb' : b ∈ d.radicalRoots i
    · rw [ite_eq_left hb']
      by_cases ht : d.orient a b ∈ d.radicalRoots i
      · rw [ite_eq_left ht]
        exact (h.orient_nonneg har hb).2
      rw [ite_eq_right ht,add_zero]
      exact le_of_not_ge (fun hl => ht (h.orient_member hi har hb' hl))
    rw [ite_eq_right hb',zero_add]
    by_cases ht : d.orient a b ∈ d.radicalRoots i
    · rw [ite_eq_left ht]
      refine le_of_not_ge fun hl => hb' ?_
      rw [← h.orient_twice har hb]
      exact h.orient_member hi har ht hl
    rw [ite_eq_right ht]
  rw [ite_eq_left ha,(d.reflection _ har).1]
  decide

theorem determinant_zero (ha : a ∈ d.roots) (hz : a ∉ d.radicalRoots i) :
    Lattice.pair (d.determinantWeight i) (d.coroot a) = 0 := by
  have h₀ : d.metric a i = 0 := le_antisymm
    (le_of_not_gt fun hm => hz (Finset.mem_filter.mpr ⟨ha,hm⟩)) (d.metric_of_dominant hi ha)
  have hm (b : F.P) (hb : b ∈ d.radicalRoots i) :=
    h.reflect_member hi ha hb (.inr h₀)
  have he (b : F.P) : d.rootReflection a (d.rootReflection a b) = b := by
    rw [← mul_apply_eq_comp,d.reflection_involution a ha,one_apply_eq_self]
  have ht : d.rootReflection a (d.determinantWeight i) = d.determinantWeight i := by
    rw [determinantWeight,map_sum]
    exact Finset.sum_bij (fun b _ => d.rootReflection a b) hm
      (fun b _ c _ hbc => (he b).symm.trans (by rw [hbc,he]))
      (fun b hb => ⟨_,hm b hb,he b⟩) (fun _ _ => rfl)
  rw [d.reflection_apply,sub_eq_self] at ht
  exact (smul_eq_zero.mp ht).resolve_right ((d.positive _).mp ha).1

end Signed

theorem Opposes.determinant (o : d.Opposes) (w : d.Representative) (hi : i ∈ d.Γ) :
    d.determinantWeight i ∈ d.Γ := by
  have he := (d.mem_Γ i).mp hi
  have hm (b : F.P) (hb : b ∈ d.radicalRoots i) : -d.w₀ b ∈ d.radicalRoots i := by
    obtain ⟨hr,hp⟩ := d.mem_radicalRoots.mp hb
    refine d.mem_radicalRoots.mpr ⟨o _ hr,?_⟩
    rw [he,o.pair w i b hr]
    exact hp
  rw [d.mem_Γ,determinantWeight,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun b _ => -d.w₀ b) hm
    (fun _ _ _ _ he => d.w₀.injective (neg_injective he))
    (fun b hb => ⟨_,hm b hb,by rw [map_neg,w.involution,neg_neg]⟩)
    (fun b _ => by rw [map_neg,w.involution,neg_neg])

end
end CharTwo.AffineGroup.Flag.Data
