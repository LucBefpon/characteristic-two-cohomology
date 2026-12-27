import CharTwo.SymbolRootPositive
import CharTwo.CascadeOrder

/-!
# The product in the cascade interchanges all root signs

In each recursive subsystem a highest root has nonnegative coroot
pairings on all positive roots. Its reflection makes the positive
degrees negative. Later reflections preserve these degrees and act on
the subsystem of degree zero. The product therefore interchanges the
two positive systems without choosing simple roots or classifying the
components.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  {S C T : Finset F.P} {a b : F.P}

def reflectSum (C : Finset F.P) (x : F.P) : F.P :=
  x - ∑ b ∈ C, Lattice.pair x (d.coroot b) • b

variable {d}

theorem step_degree (ha : a ∈ d.roots)
    (hc : ∀ b ∈ C, Lattice.pair b (d.coroot a) = 0) (x : F.P) :
    d.reflectSum (insert a C) x = d.rootReflection a (d.reflectSum C x) ∧
      Lattice.pair (d.reflectSum (insert a C) x) (d.coroot a) = -Lattice.pair x (d.coroot a) := by
  have he := (d.reflection a ha).1
  have hn : a ∉ C := fun h => by have := hc a h; omega
  have hz : Lattice.pair (d.reflectSum C x) (d.coroot a) = Lattice.pair x (d.coroot a) := by
    rw [reflectSum,sub_pair,sum_pair,Finset.sum_eq_zero (fun b hb => by
      rw [smul_pair,hc b hb,mul_zero]),sub_zero]
  have hm : d.reflectSum (insert a C) x = d.rootReflection a (d.reflectSum C x) := by
    rw [reflection_apply,hz,reflectSum,Finset.sum_insert hn,add_comm,sub_add_eq_sub_sub]
    rfl
  refine ⟨hm,?_⟩
  rw [hm,reflection_apply,sub_pair,smul_pair,he,hz]
  omega

theorem SignedOn.reflectSum (h : d.SignedOn S) (hs : S ⊆ d.roots)
    (c : Cascade d.coroot T C) (ht : T ⊆ S) (hb : b ∈ S) :
    d.reflectSum C b ∈ S ∨ -d.reflectSum C b ∈ S := by
  induction c with
  | empty => exact Or.inl (by simpa only [Data.reflectSum,Finset.sum_empty,sub_zero] using hb)
  | @step T C a high rest ih =>
    have ha := ht high.1
    have hp (x : F.P) (hx : x ∈ C) := (Finset.mem_filter.mp (rest.subset hx)).2
    rw [(step_degree (hs ha) hp b).1]
    rcases ih ((Finset.filter_subset _ _).trans ht) with hp|hn
    · exact h a ha _ hp
    · have he := h a ha _ hn
      rw [map_neg,neg_neg] at he
      exact he.symm

theorem SignedOn.reflectSum_negative (h : d.SignedOn S) (hs : S ⊆ d.roots)
    (c : Cascade d.coroot S C) (hb : b ∈ S) : -d.reflectSum C b ∈ S := by
  induction c with
  | empty => simp at hb
  | @step S C a high rest ih =>
    have hp (x : F.P) (hx : x ∈ C) := (Finset.mem_filter.mp (rest.subset hx)).2
    by_cases hz : Lattice.pair b (d.coroot a) = 0
    · have hn : a ∉ C := fun h => by
        have he := (d.reflection a (hs high.1)).1
        have := hp a h
        omega
      have he : d.reflectSum (insert a C) b = d.reflectSum C b := by
        rw [Data.reflectSum,Finset.sum_insert hn,hz,zero_smul,zero_add]
        rfl
      rw [he]
      exact (Finset.mem_filter.mp (ih (h.perp a) ((Finset.filter_subset _ _).trans hs)
        (Finset.mem_filter.mpr ⟨hb,hz⟩))).1
    · apply (h.reflectSum hs (.step high rest) (Finset.Subset.refl _) hb).resolve_left
      intro hm
      have h₁ := h.highest_nonneg hs high b hb
      have h₂ := h.highest_nonneg hs high _ hm
      rw [(step_degree (hs high.1) hp b).2] at h₂
      omega

theorem Signed.cascade_negative (h : d.Signed) (ha : a ∈ d.roots) :
    -d.cascadeAction a ∈ d.roots := by
  rw [d.cascadeAction_apply]
  exact h.reflectSum_negative (Finset.Subset.refl _) d.recursion ha

theorem Signed.opposes (h : d.Signed) (e : d.Expansion) : d.Opposes := by
  intro a ha
  have hn := h.cascade_negative ha
  rw [d.expansion_iff.mp e] at hn
  exact hn

end
end CharTwo.AffineGroup.Flag.Data
