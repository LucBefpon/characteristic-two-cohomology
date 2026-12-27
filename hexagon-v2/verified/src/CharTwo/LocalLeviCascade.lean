import CharTwo.LocalLeviCoroot

/-!
# The cascade on the smaller character lattice

On the image subsystem, every nonzero sum of positive roots has
a lift of strictly positive ambient height. A root of maximal
ambient height is therefore highest after restriction as well.
-/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} (L : LeviInput p a) {S : Finset F.P} {T : Finset (Lattice L.rank)}

theorem lift_positive (h : d.PositiveHeights) (hs : S ⊆ d.perp d.roots a)
    (hr : Lattice.Restriction d.coroot L.y S T L.restrict)
    {x : Lattice L.rank} (hx : x ∈ AddSubmonoid.closure (T : Set (Lattice L.rank))) :
    x = 0 ∨ ∃ y, L.restrict y = x ∧ Lattice.pair y (d.coroot a) = 0 ∧ 0 < d.height y := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    change x ∈ T at hx
    rw [← hr.image] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy,hp⟩ := Finset.mem_filter.mp (hs hy)
    exact .inr ⟨_,rfl,hp,h _ hy⟩
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl|⟨u,rfl,hu,hp⟩
    · rwa [zero_add]
    rcases hy with rfl|⟨v,rfl,hv,hq⟩
    · rw [add_zero]
      exact .inr ⟨u,rfl,hu,hp⟩
    exact .inr ⟨u+v,map_add _ _ _,by rw [add_pair,hu,hv,zero_add],
      by rw [d.height_add]; exact add_pos hp hq⟩

theorem highest (h : d.PositiveHeights) (hs : S ⊆ d.perp d.roots a)
    (hr : Lattice.Restriction d.coroot L.y S T L.restrict)
    (hb : b ∈ S) (hm : ∀ x ∈ S, d.height x ≤ d.height b) : Highest T (L.restrict b) := by
  refine ⟨hr.mem hb,?_⟩
  intro x hx hpos
  rcases L.lift_positive h hs hr hpos with he|⟨y,he,hp,hy⟩
  · exact sub_eq_zero.mp he
  rw [← hr.image] at hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  have he' : u-b = y := L.injective
    (by rw [sub_pair,(Finset.mem_filter.mp (hs hu)).2,(Finset.mem_filter.mp (hs hb)).2,sub_zero])
    hp (by rw [map_sub,he])
  have ht := hm u hu
  rw [← he',height,sub_pair] at hy
  unfold height at ht
  omega


theorem cascade_rec (h : d.PositiveHeights) (hs : S ⊆ d.perp d.roots a)
    (hr : Lattice.Restriction d.coroot L.y S T L.restrict) : ∃ C, Cascade L.y T C := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · have he : T = ∅ := by rw [← hr.image,Finset.image_empty]
      rw [he]
      exact ⟨∅,.empty⟩
    obtain ⟨b,hb,hm⟩ := Finset.exists_max_image S d.height hne
    have hl : d.perp S b ⊂ S := by
      refine ⟨Finset.filter_subset _ _,fun he => ?_⟩
      have hh := (Finset.mem_filter.mp (he hb)).2
      rw [(d.reflection _ (Finset.mem_filter.mp (hs hb)).1).1] at hh
      contradiction
    obtain ⟨C,hc⟩ := ih _ hl (hl.1.trans hs) (hr.perp hb)
    exact ⟨_,.step (L.highest h hs hr hb hm) hc⟩

variable [Infinite K]
theorem cascade (h : d.PositiveHeights) : ∃ C, Cascade L.y L.roots C :=
  L.cascade_rec h (Finset.Subset.refl _) L.restriction

theorem orthogonal {C : Finset F.P} (hc : Cascade d.coroot (d.perp d.roots a) C) :
    d.OrthogonalSet C := by
  have hs : d.perp d.roots a ⊆ d.roots := Finset.filter_subset _ _
  exact ⟨hc.subset.trans hs,fun _ hb _ he hn => d.perpendicular hc hs hb he hn⟩

end
end CharTwo.AffineGroup.Flag.Data.LeviInput
