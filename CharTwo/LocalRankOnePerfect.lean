import CharTwo.LocalLeviTangent

/-!
# A solvable subgroup cannot contain both opposite parameters

The rank-one identity puts the coroot torus in the subgroup.
Commuting with one of its points gives every parameter element.
Iteration applies this to every term of the derived series.
-/
namespace CharTwo.AffineGroup.Flag
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {J : Subgroup (G.Point K)}

theorem Parameter.inverse (q : F.Parameter a) (x : K) : (q.u x)⁻¹ = q.u (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← q.add,add_neg_cancel,q.zero])

theorem Parameter.in_derived [Infinite K] (q : F.Parameter a) (b : F.Y)
    (hne : Lattice.pair a b ≠ 0) (hT : ∀ z : Kˣ, F.T.τ (cocharacter b z) ∈ J)
    (hu : ∀ x, q.u x ∈ J) (x : K) : q.u x ∈ ⁅J,J⁆ := by
  obtain ⟨z,hz⟩ : ∃ z : Kˣ, z^Lattice.pair a b ≠ 1 := by
    by_contra! h
    exact hne (powers_separate h)
  let c : K := ↑(z^Lattice.pair a b)
  have hc : c - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hz (Units.ext h))
  let y := x / (c - 1)
  have he : c*y + -y = x := by
    rw [← sub_eq_add_neg,← sub_one_mul,show y = _ from rfl,mul_div_cancel₀ _ hc]
  have hm := Subgroup.commutator_mem_commutator (hT z) (hu y)
  rw [commutatorElement_def,q.scales,character_pair,q.inverse,← q.add,he] at hm
  exact hm

namespace Data.Root
variable [Infinite K] [CharP K 2] (q : d.Root a) (ha : a ∈ d.roots)
    (hp : ∀ x, q.plus.u x ∈ J) (hm : ∀ x, q.minus.u x ∈ J)
include ha hp hm

theorem in_series (n : ℕ) :
    (∀ x, q.plus.u x ∈ (Subgroup.derivedSeries J n).map J.subtype) ∧
    (∀ x, q.minus.u x ∈ (Subgroup.derivedSeries J n).map J.subtype) := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero,Subgroup.map_top,Subgroup.range_subtype];exact ⟨hp,hm⟩
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator]
    have h := q.coroot_in ih.1 ih.2
    exact ⟨q.plus.in_derived _ (by rw [(d.reflection _ ha).1];decide) h ih.1,
      q.minus.in_derived _ (by rw [neg_pair,(d.reflection _ ha).1];decide) h ih.2⟩

theorem not_solvable (hs : Group.IsSolvable J) : False := by
  obtain ⟨n,hn⟩ := (Group.isSolvable_def J).mp hs
  have h := q.in_series ha hp hm n
  rw [hn,Subgroup.map_bot] at h
  exact q.not_unipotent ha (fun g hg => ⟨0,by rw [Subgroup.mem_bot.mp hg,one_pow]⟩) h.1 h.2

end Data.Root
end
end CharTwo.AffineGroup.Flag
