import CharTwo.CascadeBasis

/-!
# Finite generators of the self-dual dominant monoid

Instead of choosing fundamental weights, embed the indecomposables by
their actual coroot pairings. Different indecomposables give an antichain
in a finite product of copies of the natural numbers. The expansion
supplies a strictly positive integral grading for the induction.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)

def labels (i : d.Λ) (a : d.roots) : ℕ :=
  (Lattice.pair i.val (d.coroot a.val)).toNat

theorem labels_eq (i : d.Λ) (a : d.roots) :
    (d.labels i a : ℤ) = Lattice.pair i.val (d.coroot a.val) :=
  Int.toNat_of_nonneg (i.property.2 a.val a.property)

theorem labels_le {i j : d.Λ} (h : d.labels i ≤ d.labels j) :
    ∃ k : d.Λ, i+k = j := by
  have hm : j.val - i.val ∈ d.Λ := by
    refine ⟨d.Γ.sub_mem j.property.1 i.property.1,fun a ha => ?_⟩
    rw [sub_pair,sub_nonneg,← d.labels_eq i ⟨a,ha⟩,← d.labels_eq j ⟨a,ha⟩]
    exact Int.ofNat_le.mpr (h _)
  exact ⟨⟨_,hm⟩,Subtype.ext (add_sub_cancel _ _)⟩

def atoms : Set d.Λ :=
  {i | i ≠ 0 ∧ ∀ j k : d.Λ, j+k = i → j = 0 ∨ k = 0}

theorem atom_eq {i j : d.Λ} (hi : i ∈ d.atoms) (hj : j ∈ d.atoms)
    (h : d.labels i ≤ d.labels j) : i = j := by
  obtain ⟨k,hk⟩ := d.labels_le h
  rw [(hj.2 i k hk).resolve_left hi.1,add_zero] at hk
  exact hk

theorem atoms_finite : d.atoms.Finite := by
  have ha : IsAntichain (· ≤ ·) (d.labels '' d.atoms) := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ h hle
    exact h (congrArg d.labels (d.atom_eq hi hj hle))
  exact (WellQuasiOrderedLE.finite_of_isAntichain ha).of_finite_image
    (fun _ hi _ hj he => d.atom_eq hi hj he.le)

variable {d}
namespace Expansion
variable (e : d.Expansion)
include e

theorem degree_pos {i : d.Λ} (hi : i ≠ 0) : 0 < d.degree i.val :=
  lt_of_le_of_ne (d.degree_nonneg i) (fun h => hi (e.degree_eq_zero.mp h.symm))

theorem induction {P : d.Λ → Prop} (unit : P 0) (atom : ∀ i ∈ d.atoms, P i)
    (mul : ∀ i j, P i → P j → P (i+j)) (i : d.Λ) : P i := by
  suffices ∀ n : ℕ, ∀ i : d.Λ, d.degree i.val < n → P i from
    this ((d.degree i.val).toNat+1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    have := d.degree_nonneg i
    omega
  | succ n ih =>
    intro i hi
    by_cases he : i = 0
    · exact he.symm ▸ unit
    by_cases hm : i ∈ d.atoms
    · exact atom _ hm
    have hf : ¬ ∀ j k : d.Λ, j+k = i → j = 0 ∨ k = 0 := fun h => hm ⟨he,h⟩
    push Not at hf
    obtain ⟨j,k,rfl,hj,hk⟩ := hf
    have := e.degree_pos hj
    have := e.degree_pos hk
    rw [AddSubmonoid.coe_add,d.degree_add] at hi
    exact mul j k (ih j (by omega)) (ih k (by omega))

theorem atoms_generate : AddSubmonoid.closure d.atoms = ⊤ := by
  apply eq_top_iff.mpr
  intro i _
  exact e.induction (P := fun x => x ∈ AddSubmonoid.closure d.atoms)
    (AddSubmonoid.zero_mem _) (fun _ h => AddSubmonoid.subset_closure h)
    (fun _ _ => AddSubmonoid.add_mem _) i

theorem monoid_finite : AddMonoid.FG d.Λ :=
  AddMonoid.fg_iff.mpr ⟨d.atoms,e.atoms_generate,d.atoms_finite⟩

end Expansion
end
end CharTwo.AffineGroup.Flag.Data
