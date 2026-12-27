import CharTwo.SymbolParityDominance
import CharTwo.SymbolPGLDegrees

/-! # Odd cohomology vanishes exactly when every self-dual height is even

The degree-support lemmas reused here quantify over arbitrary reductive
groups. Their namespaces record the examples where they were first needed.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)

include red in
theorem cup_degree_support (q : ℕ) : G.Hq q ≠ ⊥ ↔ ∃ i : d.Λ, d.degree i.val = q := by
  constructor
  · intro hn
    obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hn
    exact SL2.dominant_of_degree red d hx hne
  rintro ⟨i,hi⟩
  exact PGL2.nonzero_of_dominant red d i q hi

omit [IsAlgClosed K] in
theorem parity_zero_iff (G : AffineGroup K A) (q : ℕ) : G.FirstExtq q = ⊥ ↔ G.Hq q = ⊥ := by
  rw [← G.barExt_degree]
  exact Submodule.map_eq_bot_iff (e := G.barExt.toLinearEquiv)

include red

theorem ext_degree_support (q : ℕ) : G.FirstExtq q ≠ ⊥ ↔ ∃ i : d.Λ, d.degree i.val = q := by
  rw [ne_eq,parity_zero_iff,← ne_eq,d.cup_degree_support red]

theorem cup_odd_iff :
    (∀ q : ℕ, Odd q → G.Hq q = ⊥) ↔ ∀ x : F.P, x ∈ d.Γ → Even (d.height x) := by
  rw [← d.degree_even_iff red]
  constructor
  · intro h i
    let q := (d.degree i.val).toNat
    have he : d.degree i.val = q := (Int.toNat_of_nonneg (d.degree_nonneg i)).symm
    rw [he,Int.even_natCast,← Nat.not_odd_iff_even]
    exact fun ho => (d.cup_degree_support red q).mpr ⟨i,he⟩ (h q ho)
  intro h q ho
  by_contra hn
  obtain ⟨i,hi⟩ := (d.cup_degree_support red q).mp hn
  have he := h i
  rw [hi,Int.even_natCast,← Nat.not_odd_iff_even] at he
  exact he ho

theorem ext_odd_iff :
    (∀ q : ℕ, Odd q → G.FirstExtq q = ⊥) ↔ ∀ x : F.P, x ∈ d.Γ → Even (d.height x) := by
  simp only [parity_zero_iff]
  exact d.cup_odd_iff red

end CharTwo.AffineGroup.Flag.Data
