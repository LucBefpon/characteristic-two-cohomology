import CharTwo.SymbolRootMetric

/-!
# Both sums over the positive system are strictly dominant

For each reflection, sort the reflected roots back into the chosen
positive system. The coroot pairings cancel on roots staying positive
and double on those whose signs change. The same holds for the root
pairings, so the argument produces both strict inequalities.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) {a b : F.P}

def orient (a b : F.P) : F.P :=
  if d.rootReflection a b ∈ d.roots then d.rootReflection a b else -d.rootReflection a b

namespace Signed
variable {d} (h : d.Signed)
include h

theorem orient_mem (ha : a ∈ d.roots) (hb : b ∈ d.roots) : d.orient a b ∈ d.roots := by
  unfold orient
  split
  · assumption
  · exact (h a ha b hb).resolve_left (by assumption)

theorem orient_twice (ha : a ∈ d.roots) (hb : b ∈ d.roots) :
    d.orient a (d.orient a b) = b := by
  have he : d.rootReflection a (d.rootReflection a b) = b := by
    rw [← mul_apply_eq_comp,d.reflection_involution a ha,one_apply_eq_self]
  by_cases hn : d.rootReflection a b ∈ d.roots
  · simp only [orient,ite_eq_left hn,he,ite_eq_left hb]
  · simp only [orient,ite_eq_right hn,map_neg,he,ite_eq_right (h.asymmetric hb),neg_neg]

theorem orient_sum (ha : a ∈ d.roots) (f : F.P → ℤ) :
    ∑ b ∈ d.roots, f (d.orient a b) = ∑ b ∈ d.roots, f b := by
  apply Finset.sum_bij (fun b _ => d.orient a b)
  · exact fun _ hb => h.orient_mem ha hb
  · intro b hb c hc he
    rw [← h.orient_twice ha hb,he,h.orient_twice ha hc]
  · exact fun b hb => ⟨_,h.orient_mem ha hb,h.orient_twice ha hb⟩
  · exact fun _ _ => rfl

variable [Infinite K]

theorem orient_nonneg (ha : a ∈ d.roots) (hb : b ∈ d.roots) :
    0 ≤ Lattice.pair a (d.coroot b) + Lattice.pair a (d.coroot (d.orient a b)) ∧
    0 ≤ Lattice.pair b (d.coroot a) + Lattice.pair (d.orient a b) (d.coroot a) := by
  have he : Lattice.pair (d.rootReflection a b) (d.coroot a) = -Lattice.pair b (d.coroot a) := by
    rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection a ha).1]
    omega
  by_cases hp : d.rootReflection a b ∈ d.roots
  · have hf := (d.reflectionSymmetry a ha).pair hb hp rfl a
    change Lattice.pair (d.rootReflection a a) _ = _ at hf
    rw [d.reflection_neg a ha,neg_pair] at hf
    rw [orient,ite_eq_left hp,he]
    omega
  · have hn := (h a ha b hb).resolve_left hp
    have hf := (d.reflectionSymmetry a ha).neg.pair hb hn rfl a
    change Lattice.pair (-d.rootReflection a a) _ = _ at hf
    rw [d.reflection_neg a ha,neg_neg] at hf
    have pos := h.reflected_positive ha hb hn
    have pos' := (d.pair_positive_iff ha hb).mpr pos
    rw [orient,ite_eq_right hp,neg_pair,he,hf]
    omega

omit [Infinite K] in
theorem sum_pos (ha : a ∈ d.roots) (f : F.P → ℤ)
    (hf : ∀ b ∈ d.roots, 0 ≤ f b + f (d.orient a b)) (ha' : 0 < f a) :
    0 < ∑ b ∈ d.roots, f b := by
  have hi : d.orient a a = a := by
    rw [orient,d.reflection_neg a ha,ite_eq_right (h.asymmetric ha),neg_neg]
  have hu : 0 < ∑ b ∈ d.roots, (f b + f (d.orient a b)) :=
    Finset.sum_pos' hf ⟨a,ha,by rw [hi]; omega⟩
  rw [Finset.sum_add_distrib,h.orient_sum ha f] at hu
  omega

theorem positive : d.PositiveHeights := by
  intro a ha
  rw [d.height_sum]
  exact h.sum_pos ha (fun b => Lattice.pair a (d.coroot b))
    (fun _ hb => (h.orient_nonneg ha hb).1) (by rw [(d.reflection a ha).1]; decide)

theorem strictly_dominant (ha : a ∈ d.roots) :
    0 < ∑ b ∈ d.roots, Lattice.pair b (d.coroot a) :=
  h.sum_pos ha (fun b => Lattice.pair b (d.coroot a))
    (fun _ hb => (h.orient_nonneg ha hb).2) (by rw [(d.reflection a ha).1]; decide)

end Signed
end
end CharTwo.AffineGroup.Flag.Data
