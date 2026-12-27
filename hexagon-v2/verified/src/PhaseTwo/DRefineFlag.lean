import PhaseTwo.DFixedCover

/-! # One absolute flag suffices in Theorem D -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable [IsAlgClosed K] {F : G.Flag}


/-- Changing the based root datum does not change the combined test in D(4).
The common comparison is a single point of the dense orbit. -/
theorem flag_iff (red : G.Reductive) (d : F.Data) :
    TypeACEtaleCover red ↔ TypeAC d ∧ EtaleDerivedCover d := by
  let := red.domain
  obtain ⟨x,_,h₀,_⟩ := full_dense_model red d
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let hs := rank.spaces hd
  rw [← independent_iff_typeACEtaleCover red,← single_point_iff red h₀,
    single_point_iff_at_flag red h₀ d, independent_iff_rowBound_saturated hs.support hd
      (hs.lattice rank.central) (hs.longestRepresentative rank.central),
    rowBound_iff_typeAC hs.support,etale_iff_saturated hs.support]

theorem geometric_flag_iff (red : G.Reductive) (d : F.Data) :
    DerivedCover.Geometric red ↔ TypeAC d ∧ EtaleDerivedCover d :=
  (DerivedCover.geometric_iff red).trans (flag_iff red d)

theorem geometric_point_iff (red : G.Reductive) {x : Null G} (hx : DenseConeOrbit red x)
    (d : F.Data) : FixesKernelAt red x ↔ TypeAC d ∧ EtaleDerivedCover d :=
  (single_point_iff red hx).trans ((independent_iff_typeACEtaleCover red).trans (flag_iff red d))

theorem geometric_cover_iff {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {Y : AffineGroup K B} (red : G.Reductive) {π : Y.Hom (Commutator.group red)}
    (h : SchemeCover π) (d : F.Data) :
    DerivedCover.Geometric red ↔ TypeAC d ∧ Etale.Certificate π.pull := by
  rw [geometric_flag_iff red d, h.commutator_etale_iff red d]

end
end PhaseTwo.DRefine
