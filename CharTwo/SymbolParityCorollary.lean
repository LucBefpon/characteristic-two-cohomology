import CharTwo.SymbolParityPiece
import CharTwo.SymbolParityAdjoint
import CharTwo.SymbolParityCanonical

/-! # Corollary on the parity action and vanishing of odd cohomology -/

noncomputable section
namespace CharTwo
open scoped TensorProduct
set_option autoImplicit false

namespace AffineGroup.Flag.Data
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} [AddCommGroup M] [Module K M]

theorem mu_two_mod {R : Type} [CommRing R] (z : rootsOfUnity 2 R) (q : ℕ) :
    (z.val : R)^q = (z.val : R)^(q % 2) := by
  conv_lhs =>
    rw [← Nat.mod_add_div q 2,pow_add,pow_mul,(mem_rootsOfUnity' 2 z.val).mp z.property,
      one_pow,mul_one]

theorem parity_piece_mod [Infinite K] (d : F.Data) (V : G.Representation M)
    (P : Submodule K M) (q : ℕ) :
    d.ParityPiece V P q ↔ d.ParityPiece V P (q % 2) := by
  unfold ParityPiece
  simp_rw [fun {R : Type} [CommRing R] (z : rootsOfUnity 2 R) => mu_two_mod z q]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)

/-- Both presentations use the actual rational action on the untwisted degree.
A parity piece is a subrepresentation with the indicated scalar action over
every test algebra. The height test only needs self-dual weights. -/
structure ParityAt : Prop where
  natural : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (f : R →ₐ[K] S) (z : rootsOfUnity 2 R),
      Point.extend f (d.zeta R z) = d.zeta S (restrictRootsOfUnity f 2 z)
  central : ∀ {R : Type} [CommRing R] [Algebra K R] (z : rootsOfUnity 2 R),
    d.zeta R z ∈ Subgroup.center (G.Point R)
  congruent : ∀ a : F.P, a ∈ d.Γ → d.degree a ≡ d.height a [ZMOD 2]
  induced : ∀ {R : Type} [CommRing R] [Algebra K R] (z : rootsOfUnity 2 R)
    (a : F.P) (v : R ⊗[K] ↥(d.nabla a)),
    (Induced.rep (G.separating_of_smooth red.smooth) d.weights a).onTest R (d.zeta R z) v =
      ((z.val ^ d.height a : Rˣ) : R) • v
  cup : ∀ q : ℕ, d.ParityPiece (G.cupUntwist red.smooth).rep (Untwist.sub (G.Hq q)) (q % 2)
  ext : ∀ q : ℕ, d.ParityPiece (G.extUntwist red.smooth).rep (Untwist.sub (G.FirstExtq q)) (q % 2)
  cup_odd : (∀ q : ℕ, Odd q → G.Hq q = ⊥) ↔ ∀ a : F.P, a ∈ d.Γ → Even (d.height a)
  ext_odd : (∀ q : ℕ, Odd q → G.FirstExtq q = ⊥) ↔ ∀ a : F.P, a ∈ d.Γ → Even (d.height a)

theorem parity_at : d.ParityAt red where
  natural := d.zeta_natural
  central := d.zeta_central red
  congruent _ := d.degree_mod_height red
  induced z := d.zeta_induced z red
  cup q := (d.parity_piece_mod _ _ q).mp (d.cup_parity_piece red q)
  ext q := (d.parity_piece_mod _ _ q).mp (d.ext_parity_piece red q)
  cup_odd := d.cup_odd_iff red
  ext_odd := d.ext_odd_iff red

end AffineGroup.Flag.Data

/-- Corollary on parity in degrees.tex, with existence of all choices and
the adjoint consequence stated without choices. -/
structure CorollaryParity : Prop where
  existence : RootDataExistence
  at_pair : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data), d.ParityAt red
  adjoint : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A),
    G.Reductive → G.SchemeCenterless →
      (∀ q : ℕ, Odd q → G.Hq q = ⊥) ∧ (∀ q : ℕ, Odd q → G.FirstExtq q = ⊥)

theorem corollaryParity : CorollaryParity where
  existence := root_data_existence
  at_pair := by
    intro K _ _ _ A _ _ _ G red F d
    exact d.parity_at red
  adjoint := by
    intro K _ _ _ A _ _ _ G red
    exact AffineGroup.adjoint_odd red

end CharTwo
