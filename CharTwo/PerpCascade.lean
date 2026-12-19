import CharTwo.PerpFull
import CharTwo.MinorExistence

/-!
# A dominant root lies in the self-dual monoid

Starting with a prescribed dominant root, take any highest-root
cascade on its perpendicular subsystem. The product represents the
longest element, and sends that prescribed root to its negative.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice

namespace Lattice
variable {r : ℕ} {Y : Lattice r → Lattice r} {S : Finset (Lattice r)}

theorem cascade_exists (H : Lattice r →+ ℤ) (hp : ∀ b ∈ S, 0 < H b)
    (hy : ∀ b ∈ S, pair b (Y b) ≠ 0) : ∃ C, Cascade Y S C := by
  induction S using Finset.strongInductionOn
  next S ih =>
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      exact ⟨_,Cascade.empty⟩
    obtain ⟨a,ha,hm⟩ := Finset.exists_max_image S H h
    have high : Highest S a := by
      refine ⟨ha,fun b hb hc => ?_⟩
      have aux (v) (hv : v ∈ AddSubmonoid.closure (S : Set (Lattice r))) :
          v = 0 ∨ 0 < H v := by
        induction hv using AddSubmonoid.closure_induction with
        | mem v hv => exact Or.inr (hp v hv)
        | zero => exact Or.inl rfl
        | add x y _ _ hx hy =>
          rcases hx with rfl|hx
          · rwa [zero_add]
          rcases hy with rfl|hy
          · exact Or.inr (by rw [add_zero];exact hx)
          exact Or.inr (by rw [map_add]; exact add_pos hx hy)
      rcases aux _ hc with he|he
      · exact sub_eq_zero.mp he
      rw [map_sub] at he
      exact (not_lt.mpr (hm b hb) (sub_pos.mp he)).elim
    let T := S.filter (fun b => pair b (Y a) = 0)
    have hs : T ⊆ S := Finset.filter_subset _ _
    have hl : T ⊂ S :=
      ⟨hs,fun h' => hy a ha (Finset.mem_filter.mp (h' ha)).2⟩
    obtain ⟨C,hC⟩ := ih T hl (fun _ hb => hp _ (hs hb)) (fun _ hb => hy _ (hs hb))
    exact ⟨_,Cascade.step high hC⟩

end Lattice

namespace AffineGroup.Flag.Data
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {a : F.P} (g : d.DominantRoot a)
include g

theorem DominantRoot.perp_cascade :
    ∃ C, Cascade d.coroot (d.perp d.roots a) C := by
  let H : F.P →+ ℤ := ⟨⟨d.height,d.height_zero⟩,d.height_add⟩
  apply cascade_exists H
  · exact fun b hb => g.support.positive b (Finset.mem_filter.mp hb).1
  exact fun b hb => (d.reflection b (Finset.mem_filter.mp hb).1).1.trans_ne (by decide)

variable [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]
  (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
include h ht

theorem DominantRoot.self_dual : a ∈ d.Λ := by
  obtain ⟨C,hc⟩ := g.perp_cascade
  have ho := g.perpendicular_set hc
  have he := h.longest_of_signs (h.dense_product ht) ho.normalizes ho.involution
    (fun _ hb => g.perpendicular_negative hc hb)
  refine (d.mem_Λ _).mpr ⟨?_,g.dominant⟩
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
  change d.w₀.toLinearMap a = -a
  rw [← he,actionSet_apply,reflectSum,Finset.sum_eq_single_of_mem a (Finset.mem_insert_self _ _)]
  · exact d.reflection_neg a g.root
  intro b hb hn
  rw [ho.perp a (Finset.mem_insert_self _ _) b hb hn.symm,zero_smul]

end AffineGroup.Flag.Data
end
end CharTwo
