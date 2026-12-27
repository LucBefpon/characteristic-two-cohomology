import CharTwo.SymbolParityAction

/-! # Restriction to the actual cohomological piece as a rational representation -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
open scoped TensorProduct
variable {M : Type} [AddCommGroup M] [Module K M]
variable [Infinite K] (d : F.Data)

/-- The group action on the subspace, with its inclusion equivariant over
every base and ζ acting by the indicated character on the full tensor product. -/
def ParityPiece (V : G.Representation M) (P : Submodule K M) (q : ℕ) : Prop :=
  ∃! J : G.Representation P, Representation.TestMap J V P.subtype ∧
    ∀ (R : Type) [CommRing R] [Algebra K R] (z : rootsOfUnity 2 R) (v : R ⊗[K] ↥P),
      J.onTest R (d.zeta R z) v = ((z.val : R)^q) • v

theorem parity_piece (hd : G.separating) (V : G.Representation M) (P : Submodule K M)
    (q : ℕ) (hs : ∀ g : G.Point K, ∀ y ∈ P, V.onPoints g y ∈ P)
    (hc : ∀ (R : Type) [CommRing R] [Algebra K R] (z : rootsOfUnity 2 R) (v : R ⊗[K] ↥P),
      V.onTest R (d.zeta R z) (P.subtype.baseChange R v) =
        ((z.val : R)^q) • P.subtype.baseChange R v) :
    d.ParityPiece V P q := by
  obtain ⟨J,hJ⟩ := Representation.induce V P.subtype P.subtype_injective (fun u x => by
    rw [Submodule.range_subtype]
    exact Representation.stable_of_points hd V _ hs x.property u)
  have ht := (Representation.intertwines_test _ _ _).mp hJ
  refine ⟨J,⟨ht,?_⟩,?_⟩
  · intro R _ _ z v
    have he := hc R z v
    rw [ht R,← map_smul] at he
    apply slice_ext
    intro φ
    apply P.subtype_injective
    rw [slice_natural,slice_natural]
    exact congrArg (slice φ) he
  rintro J' ⟨hJ',_⟩
  apply Representation.equals_on_points hd
  intro g x
  apply P.subtype_injective
  rw [← (Representation.intertwines_points hd _ _ _).mp hJ,
    ← (Representation.intertwines_points hd _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr hJ')]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)

theorem cup_parity_piece (q : ℕ) :
    d.ParityPiece (G.cupUntwist red.smooth).rep (Untwist.sub (G.Hq q)) q :=
  d.parity_piece (G.separating_of_smooth red.smooth) _ _ _ (cup_parity_stable red q)
    (fun _ _ _ => d.zeta_cup red q)

theorem ext_parity_piece (q : ℕ) :
    d.ParityPiece (G.extUntwist red.smooth).rep (Untwist.sub (G.FirstExtq q)) q :=
  d.parity_piece (G.separating_of_smooth red.smooth) _ _ _ (ext_parity_stable red q)
    (fun _ _ _ => d.zeta_ext red q)

end CharTwo.AffineGroup.Flag.Data
