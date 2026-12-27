import CharTwo.SymbolParityTrivial
import CharTwo.SymbolParityVanishing
import CharTwo.Main

/-! # Vanishing of odd cohomology for groups with trivial scheme center -/

noncomputable section
namespace CharTwo.AffineGroup
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- The center functor is trivial on every algebra. The inner test makes centrality
of an R-point stable under all changes of base from R. -/
def SchemeCenterless : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R),
    (∀ (S : Type) [CommRing S] [Algebra K S] (f : R →ₐ[K] S),
      Point.extend f x ∈ Subgroup.center (G.Point S)) → x = 1

variable {G} {F : G.Flag} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  (d : F.Data) (red : G.Reductive)
include red

theorem Flag.Data.adjoint_heights (hc : G.SchemeCenterless) (a : F.P) : Even (d.height a) :=
  d.zeta_sign_iff.mp (hc _ _ (fun _ _ _ => d.zeta_scheme_center red _)) a

/-- The odd pieces of both actual gradings vanish, without an input flag. -/
theorem adjoint_odd (hc : G.SchemeCenterless) :
    (∀ q : ℕ, Odd q → G.Hq q = ⊥) ∧ (∀ q : ℕ, Odd q → G.FirstExtq q = ⊥) := by
  obtain ⟨⟨F⟩,hF⟩ := root_data_existence K G red
  obtain ⟨d⟩ := hF F
  have h := fun a (_ : a ∈ d.Γ) => d.adjoint_heights red hc a
  exact ⟨(d.cup_odd_iff red).mpr h,(d.ext_odd_iff red).mpr h⟩

theorem Flag.Data.root_span_even {a : F.P}
    (ha : a ∈ Submodule.span ℤ (d.roots : Set F.P)) : Even (d.height a) := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact d.height_root_even red ha
  | zero => rw [d.height_zero]; exact ⟨0,(add_zero _).symm⟩
  | add a b _ _ h₁ h₂ => rw [d.height_add]; exact h₁.add h₂
  | smul n a _ h =>
    rw [Flag.Data.height,smul_pair]
    exact Even.mul_left h n

/-- A separate lattice criterion, also applying when only self-dual characters
are required to belong to the root lattice. -/
theorem Flag.Data.root_lattice_odd (hs : d.Γ ≤ Submodule.span ℤ (d.roots : Set F.P)) :
    (∀ q : ℕ, Odd q → G.Hq q = ⊥) ∧ (∀ q : ℕ, Odd q → G.FirstExtq q = ⊥) :=
  ⟨(d.cup_odd_iff red).mpr (fun _ ha => d.root_span_even red (hs ha)),
    (d.ext_odd_iff red).mpr (fun _ ha => d.root_span_even red (hs ha))⟩

end CharTwo.AffineGroup
