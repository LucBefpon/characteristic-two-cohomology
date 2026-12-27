import CharTwo.SymbolReflectionPairing

/-!
# Positivity from the recursive choice of highest roots

Suppose all reflected roots occur with one of the two signs. A
highest root cannot have its negative in the monoid of positive roots.
Its coroot is nonnegative on the whole system. The degree-zero part
of the positive monoid is exactly the positive monoid of the remaining
system. Recursion therefore excludes negative roots even in the
positive monoid. This needs no choice of simple roots.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  {S C : Finset F.P} {a b : F.P}

/-- Reflection closure of a set of roots with signs forgotten. -/
def SignedOn (S : Finset F.P) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, d.rootReflection a b ∈ S ∨ -d.rootReflection a b ∈ S

abbrev Signed := d.SignedOn d.roots

variable {d}

theorem SignedOn.perp (h : d.SignedOn S) (a : F.P) :
    d.SignedOn (S.filter (fun b => Lattice.pair b (d.coroot a) = 0)) := by
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  have he : Lattice.pair (d.rootReflection x y) (d.coroot a) = 0 := by
    rw [reflection_apply,sub_pair,smul_pair,hy',hx',mul_zero,sub_zero]
  rcases h x hx y hy with hp|hn
  · exact Or.inl (Finset.mem_filter.mpr ⟨hp,he⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hn,by rw [neg_pair,he,neg_zero]⟩)

theorem closure_degree (S : Finset F.P) (y : F.Y)
    (h : ∀ x ∈ S, 0 ≤ Lattice.pair x y) {x : F.P}
    (hx : x ∈ AddSubmonoid.closure (S : Set F.P)) :
    0 ≤ Lattice.pair x y ∧ (Lattice.pair x y = 0 →
      x ∈ AddSubmonoid.closure (↑(S.filter (fun b => Lattice.pair b y = 0)) : Set F.P)) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    exact ⟨h x hx,fun he => AddSubmonoid.subset_closure (Finset.mem_filter.mpr ⟨hx,he⟩)⟩
  | zero => exact ⟨(zero_pair _).ge,fun _ => AddSubmonoid.zero_mem _⟩
  | add x z _ _ hx hz =>
    rw [add_pair]
    exact ⟨add_nonneg hx.1 hz.1,fun he => AddSubmonoid.add_mem _ (hx.2 (by omega)) (hz.2 (by omega))⟩

theorem highest_not_neg (hs : S ⊆ d.roots) (high : Highest S a) :
    -a ∉ AddSubmonoid.closure (S : Set F.P) := by
  intro hn
  have hall : ∀ x ∈ S, x = a := fun x hx => high.2 x hx
    (by rw [sub_eq_add_neg]; exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hx) hn)
  have he := (d.reflection a (hs high.1)).1
  have hz := (closure_degree S (d.coroot a) (fun x hx => by rw [hall x hx,he]; decide) hn).1
  rw [neg_pair,he] at hz
  exact (by decide : ¬ (0 : ℤ) ≤ -2) hz

theorem SignedOn.highest_nonneg (h : d.SignedOn S) (hs : S ⊆ d.roots)
    (high : Highest S a) (b : F.P) (hb : b ∈ S) : 0 ≤ Lattice.pair b (d.coroot a) := by
  by_contra! hn
  let n := (-Lattice.pair b (d.coroot a)-1).toNat
  have hn' : Lattice.pair b (d.coroot a) = -((n : ℤ)+1) := by unfold n; omega
  have he : d.rootReflection a b = (b+n • a)+a := by
    rw [reflection_apply,hn',neg_smul,sub_neg_eq_add,add_smul,natCast_zsmul,one_smul,add_assoc]
  let U := AddSubmonoid.closure (S : Set F.P)
  have hba : b+n • a ∈ U := U.add_mem (AddSubmonoid.subset_closure hb)
    (U.nsmul_mem (AddSubmonoid.subset_closure high.1) _)
  rcases h a high.1 b hb with hp|hm
  · have eq := high.2 _ hp (by rw [he,add_sub_cancel_right]; exact hba)
    have hb' : b = -a := by
      have e := congrArg (d.rootReflection a) eq
      rw [← mul_apply_eq_comp,d.reflection_involution _ (hs high.1),one_apply_eq_self,
        d.reflection_neg _ (hs high.1)] at e
      exact e
    exact highest_not_neg hs high (AddSubmonoid.subset_closure (hb' ▸ hb))
  · have hh := U.add_mem hba (AddSubmonoid.subset_closure hm)
    rw [he,← sub_eq_add_neg,← sub_sub,sub_self,zero_sub] at hh
    exact highest_not_neg hs high hh

theorem SignedOn.pointed (c : Cascade d.coroot S C) (hs : S ⊆ d.roots)
    (h : d.SignedOn S) : ∀ b ∈ S, -b ∉ AddSubmonoid.closure (S : Set F.P) := by
  induction c with
  | empty => simp
  | @step S C a high rest ih =>
    intro b hb hn
    have hp := h.highest_nonneg hs high
    have hz := closure_degree S (d.coroot a) hp hn
    have he : Lattice.pair b (d.coroot a) = 0 := by
      have hh := hz.1
      rw [neg_pair] at hh
      exact le_antisymm (by omega) (hp b hb)
    exact ih ((Finset.filter_subset _ _).trans hs) (h.perp a) b
      (Finset.mem_filter.mpr ⟨hb,he⟩) (hz.2 (by rw [neg_pair,he,neg_zero]))

theorem Signed.no_negative (h : d.Signed) (ha : a ∈ d.roots) :
    -a ∉ AddSubmonoid.closure (d.roots : Set F.P) :=
  h.pointed d.recursion (Finset.Subset.refl _) a ha

theorem Signed.asymmetric (h : d.Signed) (ha : a ∈ d.roots) : -a ∉ d.roots :=
  fun he => h.no_negative ha (AddSubmonoid.subset_closure he)

theorem Signed.reflected_positive (h : d.Signed) (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (hn : -d.rootReflection a b ∈ d.roots) : 0 < Lattice.pair b (d.coroot a) := by
  by_contra! he
  let U := AddSubmonoid.closure (d.roots : Set F.P)
  have hh := U.nsmul_mem (AddSubmonoid.subset_closure ha) (-Lattice.pair b (d.coroot a)).toNat
  rw [← natCast_zsmul,Int.toNat_of_nonneg (by omega),neg_smul] at hh
  have hh' := U.add_mem hh (AddSubmonoid.subset_closure hn)
  rw [reflection_apply,neg_sub,← add_sub_assoc,neg_add_cancel,zero_sub] at hh'
  exact h.no_negative hb hh'

end
end CharTwo.AffineGroup.Flag.Data
