import PhaseTwo.ManuscriptLateChain

/-! # Theorem 12.6, triviality of the residual covering kernel

For a semisimple group whose simple components have Cartan type C,
an étale simply connected covering is already an isomorphism. The
kernel calculation uses all test rings.
-/
namespace PhaseTwo.ManuscriptLate.SymplecticBlocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.DerivedCover PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_kernel (honto : Function.Surjective (restriction d))
    {R : Type} [CommRing R] [Algebra K R] {z : Node d → Rˣ}
    (hz : scTorusMap d R z = 1) : z = 1 := by
  funext i
  have h := (scTorusMap_one z).mp hz
    (show (Pi.single i 1 : Node d → ℤ) ∈ (restriction d).range from honto _)
  rw [LinearMap.mem_ker,monomials_single] at h
  exact congrArg Additive.toMul h

theorem simply (hs : Semisimple G) (hc : AllC d) (h : EtaleCover G) :
    DerivedCover.SimplyConnected G := by
  have red := hs.reductive
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let J := _root_.commutator (G.Point K)
  have hi : Function.Injective (Hull.incl J).pull := by
    intro a b e
    apply G.separating_of_smooth red.smooth
    intro x
    have hx : x ∈ J := by
      dsimp only [J]
      rw [hs.perfect]
      exact Subgroup.mem_top _
    exact congrArg (Hull.member J hx).eval e
  obtain ⟨u,_⟩ := tower_iso (Hom.id (Hull.scheme J)) (Hull.incl J) (fun _ _ e => e) hi
    (le_antisymm (fun a _ => Hull.onto J a) (fun a _ => ⟨a,rfl⟩))
  obtain ⟨B,_,_,_,Y,π,hπ,he⟩ := (EtaleCover.iso_iff u).mpr h
  obtain ⟨μ⟩ := oddWeights_iff_saturated.mpr
    ((etale_iff_saturated rank.support).mp ((hπ.etale_iff red d).mp he))
  have honto := onto rank.support hc μ
  obtain ⟨q⟩ := hπ.based red d
  have hr : (Hom.id Y).pull.range = π.pull.range := by
    apply le_antisymm
    · intro a _
      apply (hπ.isogeny.rightInvariants_eq a).mpr
      intro R _ _ x c e
      have hg : (⟨c,MonoidHom.mem_ker.mpr e⟩ : (π.point (R := R)).ker) = 1 := by
        apply (q.kernelEquiv hπ R).symm.injective
        rw [map_one]
        exact Subtype.ext (torus_kernel honto (MonoidHom.mem_ker.mp (Subtype.property _)))
      have hh : c = 1 := congrArg Subtype.val hg
      rw [hh,mul_one]
    exact fun a _ => ⟨a,rfl⟩
  obtain ⟨e,_⟩ := tower_iso (Hom.id Y) π (fun _ _ h' => h') hπ.isogeny.pull_injective hr
  exact (hπ.simply.iso e).iso u

theorem reduced_simply (red : G.Reductive) (hc : AllC d)
    (h : IsReduced (G.Q ⧸ G.polyD.equations) ∨ IsReduced (A ⧸ Inversion.equations G.σ)) :
    Semisimple G ∧ DerivedCover.SimplyConnected G := by
  obtain ⟨hs,he⟩ := reduced_cover red h
  exact ⟨hs,simply hs hc he⟩

end
end PhaseTwo.ManuscriptLate.SymplecticBlocks
