import CharTwo.SymbolParityCenter

/-! # The test-ring homomorphism ζ takes values in the scheme center -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)
include red

theorem zeta_commute (z : rootsOfUnity 2 R) (x : G.Point R) : Commute (d.zeta R z) x := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  let C : Submonoid (G.Point K) := {
    carrier := {g | Commute (d.zeta R z) (base R g)}
    one_mem' := show Commute _ (base R (1 : G.Point K)) by rw [base_one]; exact Commute.one_right _
    mul_mem' := fun {g j} hg hj => show Commute (d.zeta R z) (base R (g*j)) by
      rw [base_mul]
      exact Commute.mul_right hg hj }
  have hu : F.U ⊆ C := p.upper.trans (Submonoid.closure_le.mpr (by
    rintro _ ⟨a,ha,t,rfl⟩
    exact d.zeta_parameter z (p.root a ha).plus t (d.height_root_even red ha)))
  have hv : F.Uminus ⊆ C := p.lower.trans (Submonoid.closure_le.mpr (by
    rintro _ ⟨a,ha,t,rfl⟩
    apply d.zeta_parameter z (p.root a ha).minus t
    rw [height,neg_pair]
    exact (d.height_root_even red ha).neg))
  apply commute_of_dense _ _ x
  intro a ha
  apply (rank.spaces hr).dense_product rank.central a
  rintro u hu' _ ⟨t,rfl⟩ v hv'
  exact ha _ (C.mul_mem (C.mul_mem (hu hu') (d.zeta_torus z t)) (hv hv'))

theorem zeta_central (z : rootsOfUnity 2 R) :
    d.zeta R z ∈ Subgroup.center (G.Point R) :=
  Subgroup.mem_center_iff.mpr fun x => (d.zeta_commute red z x).symm

theorem zeta_scheme_center (z : rootsOfUnity 2 R) (f : R →ₐ[K] S) :
    Point.extend f (d.zeta R z) ∈ Subgroup.center (G.Point S) := by
  rw [d.zeta_natural f]
  exact d.zeta_central red _

end CharTwo.AffineGroup.Flag.Data
