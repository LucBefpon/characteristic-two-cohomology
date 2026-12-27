import PhaseTwo.ManuscriptLateCenter
import PhaseTwo.ManuscriptNormalWeights
import PhaseTwo.ResidualRootReflection

/-! # Theorem 12.6, recognizing the middle group from weight coordinates -/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1020000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : G.Flag} {D : M.Flag} {d : F.Data} {e : D.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}
    [IsAlgClosed K]
variable [CharP K 2] [Algebra.FiniteType K A]

theorem semisimple (red : G.Reductive) (hi : Function.Injective (restriction d)) :
    Semisimple G := by
  apply semisimple_of_perfect red
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply top_unique
  rw [← Derived.center_generate red]
  refine sup_le le_rfl ?_
  intro x hx
  obtain ⟨t,rfl⟩ := Rep.fixed_maximal red F.maximal (u := x) fun t =>
    (Subgroup.mem_center_iff.mp hx (F.T.τ t)).symm
  obtain ⟨z,hz⟩ := Derived.solve_torus rank.support t (fun a ha => by
    rw [hi (ha.trans (map_zero _).symm),character_zero])
  have h := Derived.sc_mem red d z
  rwa [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,hz] at h

theorem simply (red : G.Reductive) (hb : Function.Bijective (restriction d)) :
    Semisimple G ∧ SimplyConnected G := by
  have hsem := semisimple red hb.1
  refine ⟨hsem,?_⟩
  obtain ⟨v,_⟩ := CoverAscent.hull_inverse hsem
  obtain ⟨B,_,_,_,Y,π,hπ,_,_⟩ := DerivedCover.exists_cover red d
  obtain ⟨q⟩ := hπ.based red d
  have hr : (Hom.id Y).pull.range = π.pull.range := by
    apply le_antisymm
    · intro a _
      apply (hπ.isogeny.rightInvariants_eq a).mpr
      intro R _ _ x c e
      have hg : (⟨c,MonoidHom.mem_ker.mpr e⟩ : (π.point (R := R)).ker) = 1 := by
        apply (q.kernelEquiv hπ R).symm.injective
        rw [map_one]
        exact Subtype.ext (SymplecticBlocks.torus_kernel hb.2 (MonoidHom.mem_ker.mp (Subtype.property _)))
      have hh : c = 1 := congrArg Subtype.val hg
      rw [hh,mul_one]
    exact fun a _ => ⟨a,rfl⟩
  obtain ⟨i,_⟩ := tower_iso (Hom.id Y) π (fun _ _ h => h) hπ.isogeny.pull_injective hr
  exact (hπ.simply.iso i).iso (DerivedCover.reverse v)

end
end PhaseTwo.ManuscriptLate.Perpendicular
