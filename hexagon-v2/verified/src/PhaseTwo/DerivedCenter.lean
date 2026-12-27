import PhaseTwo.DerivedGenerators

/-!
# The center surjects onto the abelianization on geometric points

Averaging a coordinate cocharacter over the Weyl group makes it
central. In an abelian quotient this raises its value to the order
of the Weyl group, a surjective operation on the split torus.
-/
namespace PhaseTwo.Derived
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {p : d.RootGroups}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem average {M : Type} [CommGroup M] (χ : G.Point K →* M)
    (d : F.Data) (k : Fin F.rank) (z : Kˣ) :
    χ (F.T.τ (cocharacter (d.central k) z)) =
      χ (F.T.τ (cocharacter (unitVector k) z)) ^ Fintype.card d.reflections := by
  let t := cocharacter (unitVector k) z
  have e (w : d.reflections) : ∃ u : TorusPoints K F.rank, χ (F.T.τ u) = χ (F.T.τ t) ∧
      ∀ a, character (w.val a) t = character a u := by
    obtain ⟨n,hn⟩ := d.reflections_normalize w.property
    obtain ⟨u,hu,ha⟩ := hn t
    refine ⟨u,?_,ha⟩
    rw [← hu,map_mul,map_mul,map_inv,mul_comm (χ n)⁻¹,mul_assoc,inv_mul_cancel,mul_one]
  choose u hu he using e
  have hm : cocharacter (d.central k) z = ∏ w, u w := by
    funext j
    rw [cocharacter,Flag.Data.central,Lattice.zpow_sum,Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro w _
    have h := he w (unitVector j)
    rwa [character_unit,show t = cocharacter (unitVector k) z by rfl,
      character_pair,pair_unit] at h
  rw [hm]
  change (χ.comp F.T.τ) (∏ w, u w) = _
  rw [map_prod]
  simp only [MonoidHom.comp_apply,hu,Finset.prod_const,Finset.card_univ]
  rfl

theorem average_central (red : G.Reductive) (d : F.Data) (k : Fin F.rank) (z : Kˣ) :
    F.T.τ (cocharacter (d.central k) z) ∈ Subgroup.center (G.Point K) := by
  let t := F.T.τ (cocharacter (d.central k) z)
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  let := red.domain
  let p := rank.rootGroups hnd
  have he : Subgroup.centralizer ({t} : Set (G.Point K)) = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p
    · rintro _ ⟨s,rfl⟩
      exact Subgroup.mem_centralizer_iff.mpr (by
        rintro _ rfl
        exact ((Commute.all _ s).map F.T.τ).eq)
    intro a ha _ x
    have hc := d.central_root a ha k
    have hc' : Lattice.pair (-a) (d.central k) = 0 := by rw [neg_pair,hc,neg_zero]
    exact ⟨Subgroup.mem_centralizer_iff.mpr (by
      rintro _ rfl
      exact (commute_parameter (p.root a ha).plus hc x z).eq),
      Subgroup.mem_centralizer_iff.mpr (by
        rintro _ rfl
        exact (commute_parameter (p.root a ha).minus hc' x z).eq)⟩
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  have hg : g ∈ Subgroup.centralizer ({t} : Set (G.Point K)) := by rw [he]; exact Subgroup.mem_top _
  exact (Subgroup.mem_centralizer_iff.mp hg t (Set.mem_singleton t)).symm

theorem torus_center (red : G.Reductive) (d : F.Data) :
    F.T.τ.range ≤ _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) := by
  let H := _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K)
  let q := Group.Abelianization.of (G := G.Point K)
  have hx (k : Fin F.rank) (u : Kˣ) : F.T.τ (cocharacter (unitVector k) u) ∈ H := by
    obtain ⟨z,rfl⟩ := roots_units u (Fintype.card_pos (α := d.reflections))
    let c := F.T.τ (cocharacter (d.central k) z)
    let s := F.T.τ (cocharacter (unitVector k) (z ^ Fintype.card d.reflections))
    have h : s * c⁻¹ ∈ _root_.commutator (G.Point K) := by
      rw [← Group.Abelianization.ker_of]
      change q (s * c⁻¹) = 1
      unfold s c
      rw [map_mul,map_inv,average q d,cocharacter_pow,map_pow,map_pow,mul_inv_cancel]
    exact Subgroup.mem_sup_of_normal_right.mpr
      ⟨_,h,c,average_central red d k z,inv_mul_cancel_right s c⟩
  rintro _ ⟨t,rfl⟩
  change t ∈ H.comap F.T.τ
  rw [← prod_units t]
  exact Subgroup.prod_mem _ (fun k _ => hx k (t k))

theorem center_generate (red : G.Reductive) :
    _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) = ⊤ := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let := red.domain
  let p := rank.rootGroups hd
  apply top_unique
  rw [← torus_generate red p,simple_eq red p]
  exact sup_le (torus_center red d) le_sup_left

theorem derived_center (red : G.Reductive) :
    ((Hull.incl (_root_.commutator (G.Point K))).point (R := K)).range ⊔
      Subgroup.center (G.Point K) = ⊤ := by
  apply top_unique
  rw [← center_generate red]
  exact sup_le_sup (show _ ≤ (Hull.embed _).range by rw [Hull.embed_range]; exact Hull.le _) le_rfl

end
end PhaseTwo.Derived
