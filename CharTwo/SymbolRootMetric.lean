import CharTwo.SymbolRootCone

/-!
# An invariant positive form over the integers

Averaging the coordinate dot product over the finite reflection
monoid gives the sign symmetry of the two coroot pairings, including
for the roots occurring at later stages of the recursion.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) {a b : F.P}

def metric (x y : F.P) : ℤ :=
  ∑ w : d.reflections, Lattice.pair (w.val x) (w.val y)

theorem metric_symm (x y : F.P) : d.metric x y = d.metric y x := by
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem metric_sub (x y z : F.P) : d.metric (x-y) z = d.metric x z - d.metric y z := by
  simp only [metric,map_sub,sub_pair,Finset.sum_sub_distrib]

theorem metric_neg (x y : F.P) : d.metric (-x) y = -d.metric x y := by
  simp only [metric,map_neg,neg_pair,Finset.sum_neg_distrib]

theorem metric_smul (n : ℤ) (x y : F.P) : d.metric (n • x) y = n * d.metric x y := by
  simp only [metric,map_smul,smul_pair,Finset.mul_sum]

theorem metric_nonneg (x : F.P) : 0 ≤ d.metric x x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem metric_pos (ha : a ≠ 0) : 0 < d.metric a a := by
  have h : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  obtain ⟨i,hi⟩ := h
  apply Finset.sum_pos' (fun w _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  refine ⟨1,Finset.mem_univ _,?_⟩
  change 0 < Lattice.pair a a
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem metric_invariant (ha : a ∈ d.roots) (x y : F.P) :
    d.metric (d.rootReflection a x) (d.rootReflection a y) = d.metric x y :=
  Equiv.sum_comp (d.permute a ha) (fun w : d.reflections => Lattice.pair (w.val x) (w.val y))

theorem metric_pair (ha : a ∈ d.roots) (x : F.P) :
    Lattice.pair x (d.coroot a) * d.metric a a = 2 * d.metric x a := by
  have he := d.metric_invariant ha x a
  rw [d.reflection_neg _ ha,d.metric_symm,d.metric_neg,d.metric_symm a,
    d.reflection_apply,d.metric_sub,d.metric_smul] at he
  omega

theorem pair_positive_iff (ha : a ∈ d.roots) (hb : b ∈ d.roots) :
    0 < Lattice.pair a (d.coroot b) ↔ 0 < Lattice.pair b (d.coroot a) := by
  have h₁ := d.metric_pos ((d.positive _).mp ha).1
  have h₂ := d.metric_pos ((d.positive _).mp hb).1
  rw [← mul_pos_iff_of_pos_right h₂,d.metric_pair hb,d.metric_symm,
    ← d.metric_pair ha,mul_pos_iff_of_pos_right h₁]

theorem pair_zero_iff (ha : a ∈ d.roots) (hb : b ∈ d.roots) :
    Lattice.pair a (d.coroot b) = 0 ↔ Lattice.pair b (d.coroot a) = 0 := by
  have h₁ := (d.metric_pos ((d.positive _).mp ha).1).ne'
  have h₂ := (d.metric_pos ((d.positive _).mp hb).1).ne'
  rw [← mul_eq_zero_iff_right h₂,d.metric_pair hb,d.metric_symm,← d.metric_pair ha,
    mul_eq_zero_iff_right h₁]

end
end CharTwo.AffineGroup.Flag.Data
