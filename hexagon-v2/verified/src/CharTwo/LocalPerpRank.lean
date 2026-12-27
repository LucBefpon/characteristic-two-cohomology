import CharTwo.LocalLongest

/-!
# The rank identity for every dominant perpendicular subsystem

Taking the trace of one minus the normalizer action on the integral
character lattice counts two for each orthogonal reflection. A dominant
root followed by any highest-root cascade on its perpendicular roots
therefore has the same length as the ambient cascade.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {C : Finset F.P} {a : F.P}

theorem actionSet_trace (hs : C ⊆ d.roots) :
    ∑ i : Fin F.rank, ((Pi.single i 1 : F.P) - d.actionSet C (Pi.single i 1)) i =
      (C.card : ℤ) * 2 := by
  classical
  have hp (i : Fin F.rank) (y : F.Y) : Lattice.pair (Pi.single i 1) y = y i := by
    rw [Lattice.pair,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same,one_mul]
    intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]
  simp only [actionSet_apply,reflectSum,sub_sub_cancel,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,hp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ ∈ C, (2:ℤ) := by
      apply Finset.sum_congr rfl
      intro b hb
      simpa only [Lattice.pair,mul_comm] using (d.reflection b (hs hb)).1
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem actionSet_card (hs : C ⊆ d.roots) (e : d.Expansion)
    (he : d.actionSet C = d.w₀.toLinearMap) : C.card = d.cascade.card := by
  have hc : d.actionSet d.cascade = d.w₀.toLinearMap := by
    rw [← d.expansion_iff.mp e]
    exact LinearMap.ext fun x => (d.cascadeAction_apply x).symm
  have h := actionSet_trace hs
  have h' := actionSet_trace d.recursion.subset
  rw [he] at h
  rw [hc] at h'
  omega

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]

namespace RootGroups.RootSpaces
variable (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (g : d.DominantRoot a) (hc : Cascade d.coroot (d.perp d.roots a) C)
include h ht g hc

theorem perp_card : C.card + 1 = d.r := by
  have ho := g.perpendicular_set hc
  have he := h.longest_of_signs (h.dense_product ht) ho.normalizes ho.involution
    (fun _ hb => g.perpendicular_negative hc hb)
  have hh := actionSet_card ho.sub (h.lattice ht) he
  have hn : a ∉ C := fun e => by
    have h' := (Finset.mem_filter.mp (hc.subset e)).2
    rw [g.two] at h'
    contradiction
  rw [Finset.card_insert_of_notMem hn] at hh
  exact hh.trans ((h.lattice ht).rank (h.longestRepresentative ht).involutive)

theorem lowerD_eq : d.lowerD a = (d.perp d.roots a).card + C.card := by
  rw [lowerD,← h.perp_card ht g hc,Nat.add_sub_cancel]

end RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag.Data
