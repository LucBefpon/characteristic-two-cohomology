import CharTwo.SymbolRootWeights

/-!
# No mixed integral combination of two cascade roots occurs

The proof uses the positive ordering in the highest-root recursion.
The sign of the coefficient of the earlier root is forced by its
coroot. A reflection in the later root then moves a proposed mixed
root strictly above the earlier highest root.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {S C : Finset F.P} {a b : F.P} {m n : ℤ}

omit [Infinite K] in
private theorem highest_no_sum (hs : S ⊆ d.roots) (high : Highest S a) (hb : b ∈ S)
    (hab : Lattice.pair a (d.coroot b) = 0) (hm : 0 < m) (hn : 0 < n) :
    m • a + n • b ∉ S := by
  intro hx
  let U := AddSubmonoid.closure (S : Set F.P)
  have hm' : (m-1) • a ∈ U := by
    have he := U.nsmul_mem (AddSubmonoid.subset_closure high.1) (m-1).toNat
    rwa [← natCast_zsmul,Int.toNat_of_nonneg (by omega)] at he
  have hn' : n • b ∈ U := by
    have he := U.nsmul_mem (AddSubmonoid.subset_closure hb) n.toNat
    rwa [← natCast_zsmul,Int.toNat_of_nonneg hn.le] at he
  have he := high.2 _ hx (by
    have h := U.add_mem hm' hn'
    rwa [sub_smul,one_smul,sub_add_eq_add_sub] at h)
  have hh := congrArg (fun x => Lattice.pair x (d.coroot b)) he
  rw [add_pair,smul_pair,smul_pair,hab,(d.reflection b (hs hb)).1,mul_zero] at hh
  omega

theorem SignedOn.no_mix_highest (h : d.SignedOn S) (hs : S ⊆ d.roots)
    (high : Highest S a) (hb : b ∈ S) (hba : Lattice.pair b (d.coroot a) = 0)
    (hm : m ≠ 0) (hn : n ≠ 0) : m • a + n • b ∉ S := by
  intro hx
  have hab := (d.pair_zero_iff (hs high.1) (hs hb)).mpr hba
  have hd := h.highest_nonneg hs high _ hx
  rw [add_pair,smul_pair,smul_pair,hba,(d.reflection a (hs high.1)).1,mul_zero] at hd
  have hp : 0 < m := by omega
  rcases lt_or_gt_of_ne hn with hl|hg
  · have he : d.rootReflection b (m • a + n • b) = m • a + (-n) • b := by
      rw [map_add,map_smul,map_smul,d.reflection_neg b (hs hb),d.reflection_apply,hab,
        zero_smul,sub_zero,neg_smul,smul_neg]
    have hh := h b hb _ hx
    rw [he] at hh
    rcases hh with hu|hu
    · exact highest_no_sum hs high hb hab hp (neg_pos.mpr hl) hu
    · have hv := h.highest_nonneg hs high _ hu
      rw [neg_pair,add_pair,smul_pair,smul_pair,hba,(d.reflection a (hs high.1)).1,mul_zero] at hv
      omega
  · exact highest_no_sum hs high hb hab hp hg hx

theorem SignedOn.no_mix (h : d.SignedOn S) (hs : S ⊆ d.roots)
    (c : Cascade d.coroot S C) (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (hm : m ≠ 0) (hn : n ≠ 0) : m • a + n • b ∉ S := by
  induction c with
  | empty => simp at ha
  | @step S C x high rest ih =>
    have hp (u : F.P) (hu : u ∈ C) := Finset.mem_filter.mp (rest.subset hu)
    rcases Finset.mem_insert.mp ha with rfl|haC
    · obtain ⟨hb',he⟩ := hp b ((Finset.mem_insert.mp hb).resolve_left hne.symm)
      exact h.no_mix_highest hs high hb' he hm hn
    rcases Finset.mem_insert.mp hb with rfl|hbC
    · obtain ⟨ha',he⟩ := hp a haC
      rw [add_comm]
      exact h.no_mix_highest hs high ha' he hn hm
    intro hx
    refine ih (h.perp x) ((Finset.filter_subset _ _).trans hs) haC hbC
      (Finset.mem_filter.mpr ⟨hx,?_⟩)
    rw [add_pair,smul_pair,smul_pair,(hp _ haC).2,(hp _ hbC).2,mul_zero,mul_zero,add_zero]

theorem RootSupport.no_mix (h : d.RootSupport)
    (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b)
    (hm : m ≠ 0) (hn : n ≠ 0)
    {v : G.lie} (hv : F.T.Weight (m • a + n • b) v) : v = 0 := by
  have hne' : m • a + n • b ≠ 0 := by
    intro he
    have hh := congrArg (fun x => Lattice.pair x (d.coroot a)) he
    rw [add_pair,smul_pair,smul_pair,
      d.perpendicular d.recursion (Finset.Subset.refl _) hb ha hne.symm,
      (d.reflection a (d.recursion.subset ha)).1,mul_zero,zero_pair] at hh
    omega
  by_contra hv'
  rcases h _ hne' v hv' hv with hp|hn'
  · exact h.signed.no_mix (Finset.Subset.refl _) d.recursion ha hb hne hm hn hp
  · rw [neg_add,← neg_smul,← neg_smul] at hn'
    exact h.signed.no_mix (Finset.Subset.refl _) d.recursion ha hb hne
      (neg_ne_zero.mpr hm) (neg_ne_zero.mpr hn) hn'

end
end CharTwo.AffineGroup.Flag.Data
