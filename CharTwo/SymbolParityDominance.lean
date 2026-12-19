import CharTwo.SymbolParityLattice

/-! # Every self-dual character is a difference of dominant self-dual characters -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)
include red

theorem parity_root_sum : d.rootSum ∈ d.Λ :=
  (regularWeight (d.parity red).signed ((d.parity red).signed.opposes
    (d.parity red).expansion)).property

/-- An explicit threshold on multiples of 2ρ for any given self-dual character. -/
theorem parity_shift (hx : x ∈ d.Γ) (m : ℕ)
    (hm : ∑ a ∈ d.roots, (Lattice.pair x (d.coroot a)).natAbs ≤ m) :
    x + m • d.rootSum ∈ d.Λ := by
  refine ⟨d.Γ.add_mem hx (d.Γ.nsmul_mem (d.parity_root_sum red).1 m),fun a ha => ?_⟩
  have hi : (Lattice.pair x (d.coroot a)).natAbs ≤ m :=
    (Finset.single_le_sum (f := fun b => (Lattice.pair x (d.coroot b)).natAbs)
      (fun _ _ => Nat.zero_le _) ha).trans hm
  have hp : 0 < Lattice.pair d.rootSum (d.coroot a) := by
    rw [rootSum,sum_pair]
    exact (d.parity red).signed.strictly_dominant ha
  rw [add_pair,← natCast_zsmul,smul_pair]
  have hl : (m : ℤ) ≤ (m : ℤ) * Lattice.pair d.rootSum (d.coroot a) :=
    le_mul_of_one_le_right (by omega) (by omega)
  omega

theorem gamma_differences (hx : x ∈ d.Γ) :
    ∃ a b : d.Λ, x = a.val - b.val := by
  let m := ∑ a ∈ d.roots, (Lattice.pair x (d.coroot a)).natAbs
  exact ⟨⟨_,d.parity_shift red hx m le_rfl⟩,⟨_,d.Λ.nsmul_mem (d.parity_root_sum red) m⟩,
    (add_sub_cancel_right _ _).symm⟩

theorem degree_even_iff : (∀ i : d.Λ, Even (d.degree i.val)) ↔
    ∀ x : F.P, x ∈ d.Γ → Even (d.height x) := by
  have hi (i : d.Λ) : Even (d.degree i.val) ↔ Even (d.height i.val) := by
    have hm := d.degree_mod_height red i.property.1
    rw [Int.even_iff,Int.even_iff,show d.degree i.val % 2 = d.height i.val % 2 from hm]
  constructor
  · intro h x hx
    obtain ⟨a,b,he⟩ := d.gamma_differences red hx
    rw [he,height,sub_pair]
    exact ((hi a).mp (h a)).sub ((hi b).mp (h b))
  exact fun h i => (hi i).mpr (h i.val i.property.1)

end CharTwo.AffineGroup.Flag.Data
