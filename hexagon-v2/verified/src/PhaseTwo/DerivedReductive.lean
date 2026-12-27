import PhaseTwo.DerivedCenter
import PhaseTwo.RepLevi

/-!
# Reductivity of the derived group

Use the connected family of simple root generators. A normal subgroup
of the derived group is also normal in G, since the center maps onto
the abelianization. This reduces the unipotent radical test directly
to the one for G.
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

theorem derived_connected (red : G.Reductive) :
    G.Connected (_root_.commutator (G.Point K) : Set (G.Point K)) := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let r := rank.rootGroups hd
  rw [← simple_eq red r]
  apply Hull.connected_generate
  rintro _ ⟨a,ha,hs,t,rfl|rfl⟩
  · refine ⟨_,(r.root a ha).plus.connected_line,⟨0,(r.root a ha).plus.zero⟩,⟨t,rfl⟩,?_⟩
    rintro _ ⟨s,rfl⟩
    exact (simple_mem r ha hs s).1
  refine ⟨_,(r.root a ha).minus.connected_line,⟨0,(r.root a ha).minus.zero⟩,⟨t,rfl⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact (simple_mem r ha hs s).2

theorem normal_in_G (red : G.Reductive) {N : Subgroup (G.Point K)}
    (h : Hull.Normalizes (_root_.commutator (G.Point K)) N) : N.Normal := by
  constructor
  intro y hy g
  obtain ⟨x,hx,c,hc,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ _root_.commutator (G.Point K) ⊔ Subgroup.center (G.Point K) by
      rw [center_generate red]; exact Subgroup.mem_top _)
  rw [mul_inv_rev,mul_assoc x c,← Subgroup.mem_center_iff.mp hc y,← mul_assoc,
    ← mul_assoc,mul_inv_cancel_right]
  exact h x hx _ hy

theorem derived_reductive (red : G.Reductive) :
    (Hull.scheme (_root_.commutator (G.Point K))).Reductive := by
  let H := _root_.commutator (G.Point K)
  let L := Hull.scheme H
  let := Hull.domain H (derived_connected red)
  have hr : Hull.RationalRadical L := by
    intro U hn hj hc hu
    have hN := red.radical K (U.map (Hull.embed H)) (normal_in_G red (Rep.image_normal hn))
      (Hull.image_closed H hj) ((Hull.image_connected H _).mpr hc) (Rep.image_unipotent hu)
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    apply Hull.point_inj H
    rw [map_one]
    exact (Subgroup.eq_bot_iff_forall _).mp hN _ ⟨x,hx,rfl⟩
  have hc := L.separating_of_reduced.geometric
  exact ⟨L.smooth_of_domain,hc,hr.geometric (hc K)⟩

end
end PhaseTwo.Derived
