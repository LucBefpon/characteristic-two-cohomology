import CharTwo.RootData

/-!
# Cascade expansion and finite rows

Evaluating characters on the chosen coroots suffices to distinguish
self-dual characters once the reflection expansion is known. In
particular, finite sublevel sets need no simply connectedness and no
assumption on the rank of the centre.
-/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

theorem Lattice.pair_sum {r : ℕ} {ι : Type} (a : Lattice r) (S : Finset ι) (f : ι → Lattice r) :
    Lattice.pair a (∑ i ∈ S, f i) = ∑ i ∈ S, Lattice.pair a (f i) := by
  simp only [Lattice.pair, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

namespace AffineGroup.Flag.Data
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag}
  (d : F.Data)

theorem degree_sum (a : F.P) : d.degree a = ∑ b ∈ d.cascade, Lattice.pair a (d.coroot b) :=
  pair_sum _ _ _

theorem height_sum (a : F.P) : d.height a = ∑ b ∈ d.roots, Lattice.pair a (d.coroot b) :=
  pair_sum _ _ _

theorem degree_nonneg (i : d.Λ) : 0 ≤ d.degree i.val := by
  rw [degree_sum]
  exact Finset.sum_nonneg fun b hb => i.property.2 b (d.recursion.subset hb)

theorem degree_le_height (i : d.Λ) : d.degree i.val ≤ d.height i.val := by
  rw [degree_sum, height_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg d.recursion.subset fun b hb _ => i.property.2 b hb

theorem height_nonneg (i : d.Λ) : 0 ≤ d.height i.val :=
  (d.degree_nonneg i).trans (d.degree_le_height i)

/-- The integral expansion of the product of the orthogonal reflections. -/
def Expansion : Prop :=
  ∀ a : F.P, a - d.w₀ a = ∑ b ∈ d.cascade, Lattice.pair a (d.coroot b) • b

namespace Expansion
variable {d} (h : d.Expansion)
include h

theorem twice {a : F.P} (ha : a ∈ d.Γ) :
    a + a = ∑ b ∈ d.cascade, Lattice.pair a (d.coroot b) • b := by
  rw [← h a, sub_eq_add_neg, ← (d.mem_Γ _).mp ha]

theorem ext {a b : F.P} (ha : a ∈ d.Γ) (hb : b ∈ d.Γ)
    (he : ∀ c ∈ d.cascade, Lattice.pair a (d.coroot c) = Lattice.pair b (d.coroot c)) : a = b := by
  have hh : a + a = b + b := by
    rw [h.twice ha, h.twice hb]
    exact Finset.sum_congr rfl fun c hc => by rw [he c hc]
  funext i
  have hi := congrFun hh i
  rw [Pi.add_apply, Pi.add_apply] at hi
  omega

theorem degree_eq_zero {i : d.Λ} : d.degree i.val = 0 ↔ i = 0 := by
  refine ⟨fun hz => Subtype.ext (h.ext i.property.1 d.Γ.zero_mem fun b hb => ?_),
    fun he => he ▸ d.degree_zero⟩
  rw [AddSubmonoid.coe_zero, zero_pair]
  have hpos := fun b hb => i.property.2 b (d.recursion.subset hb)
  have hu := Finset.single_le_sum hpos hb
  rw [← d.degree_sum, hz] at hu
  exact le_antisymm hu (hpos _ hb)

theorem height_eq_zero {i : d.Λ} : d.height i.val = 0 ↔ i = 0 :=
  ⟨fun hz => h.degree_eq_zero.mp (le_antisymm ((d.degree_le_height i).trans hz.le)
    (d.degree_nonneg i)), fun he => he ▸ d.height_zero⟩

theorem finite_degree (m : ℤ) : {i : d.Λ | d.degree i.val ≤ m}.Finite := by
  let code (i : {j : d.Λ | d.degree j.val ≤ m}) (b : d.cascade) : Fin (m.toNat+1) :=
    ⟨(Lattice.pair i.val.val (d.coroot b.val)).toNat, by
      have hi : d.degree i.val.val ≤ m := i.property
      rw [d.degree_sum] at hi
      have hb := (Finset.single_le_sum
        (fun a ha => i.val.property.2 a (d.recursion.subset ha)) b.property).trans hi
      omega⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro i j e
  refine Subtype.ext (Subtype.ext (h.ext i.val.property.1 j.val.property.1 fun b hb => ?_))
  have he : (Lattice.pair i.val.val (d.coroot b)).toNat = (Lattice.pair j.val.val (d.coroot b)).toNat :=
    congrArg Fin.val (congrFun e ⟨b,hb⟩)
  have hi := i.val.property.2 b (d.recursion.subset hb)
  have hj := j.val.property.2 b (d.recursion.subset hb)
  omega

theorem finite_height (m : ℤ) : {i : d.Λ | d.height i.val ≤ m}.Finite :=
  (h.finite_degree m).subset fun i hi => (d.degree_le_height i).trans hi

/-- Exactly the self-dual dominant weights of a given height. -/
def row (h : d.Expansion) (m : ℤ) : Finset d.Λ :=
  ((h.finite_height m).subset (t := {i : d.Λ | d.height i.val = m})
    fun _ hi => le_of_eq hi).toFinset

@[simp] theorem mem_row {i : d.Λ} {m : ℤ} : i ∈ h.row m ↔ d.height i.val = m :=
  Set.Finite.mem_toFinset _

def degrees (h : d.Expansion) (q : ℤ) : Finset d.Λ :=
  ((h.finite_degree q).subset (t := {i : d.Λ | d.degree i.val = q})
    fun _ hi => le_of_eq hi).toFinset

@[simp] theorem mem_degrees {i : d.Λ} {q : ℤ} : i ∈ h.degrees q ↔ d.degree i.val = q :=
  Set.Finite.mem_toFinset _

end Expansion
end AffineGroup.Flag.Data
end
end CharTwo
