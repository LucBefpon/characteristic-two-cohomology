import PhaseTwo.ManuscriptEarlyFormsPin

/-! # Comparison of the two integral root data -/

namespace PhaseTwo.Manuscript.Forms
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {m n : ℤ}

/-- An isomorphism of character lattices preserving the positive roots
and their dual coroots. The dual condition is equality on all characters. -/
structure Match (d : F.Data) (E : D.Data) where
  wt : F.P ≃ₗ[ℤ] D.P
  positive (a : F.P) : wt a ∈ E.roots ↔ a ∈ d.roots
  coroot (a : F.P) : a ∈ d.roots → ∀ b,
    Lattice.pair (wt b) (E.coroot (wt a)) = Lattice.pair b (d.coroot a)

abbrev Pins (E : D.Data) := ∀ a, a ∈ E.roots → Pin E a

namespace Match
variable (e : Match d E)

include e in
theorem reduced (hr : d.NoDouble) : E.NoDouble := by
  intro x hx h
  obtain ⟨a,rfl⟩ := e.wt.surjective x
  rw [← map_add] at h
  exact hr a ((e.positive a).mp hx) ((e.positive _).mp h)

theorem reflection (ha : a ∈ d.roots) (b : F.P) :
    E.rootReflection (e.wt a) (e.wt b) = e.wt (d.rootReflection a b) := by
  rw [E.reflection_apply,d.reflection_apply,e.coroot a ha,map_sub,map_smul]

theorem no_mix [Infinite K] (hs : d.RootSupport) (hu : E.RootSupport)
    (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b) (hm : m ≠ 0) (hn : n ≠ 0)
    {v : H.lie} (hv : D.T.Weight (m • e.wt a + n • e.wt b) v) : v = 0 := by
  rw [← e.wt.map_smul,← e.wt.map_smul,← e.wt.map_add] at hv
  have he : e.wt (m • a + n • b) ≠ 0 := by
    rw [e.wt.map_ne_zero_iff]
    intro h
    have hh := congrArg (fun x => Lattice.pair x (d.coroot a)) h
    rw [add_pair,smul_pair,smul_pair,
      d.perpendicular d.recursion (Finset.Subset.refl _) hb ha hne.symm,
      (d.reflection a (d.recursion.subset ha)).1,mul_zero,zero_pair] at hh
    omega
  by_contra hv'
  rcases hu _ he _ hv' hv with h|h
  · exact hs.signed.no_mix (Finset.Subset.refl _) d.recursion ha hb hne hm hn
      ((e.positive _).mp h)
  rw [← map_neg] at h
  have h' := (e.positive _).mp h
  rw [neg_add,← neg_smul,← neg_smul] at h'
  exact hs.signed.no_mix (Finset.Subset.refl _) d.recursion ha hb hne
    (neg_ne_zero.mpr hm) (neg_ne_zero.mpr hn) h'

def member (P : Pins E) (i : d.cascade) : Pin E (e.wt i.val) :=
  P _ ((e.positive i.val).mpr (d.recursion.subset i.property))

end Match

end
end PhaseTwo.Manuscript.Forms
