import PhaseTwo.ACCriterion
import PhaseTwo.DerivedCoverCoroot

/-!
# Scheme-theoretic identification of the central kernel
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

variable {B : Type} [CommRing B] [Algebra K B] {Y : AffineGroup K B}
  {π : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

open _root_.PhaseTwo.Rep
variable [IsAlgClosed K]

namespace Based
variable (q : Based d π)
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def kernelHom (R : Type) [CommRing R] [Algebra K R] :
    (scTorusMap d R).ker →* (π.point (R := R)).ker :=
  ((q.coroot R).comp (scTorusMap d R).ker.subtype).codRestrict _
    (fun z => (q.coroot_ker z.val).mpr z.property)

variable [CharP K 2] [Algebra.FiniteType K B]

theorem kernel_bijective (h : SchemeCover π) (R : Type) [CommRing R] [Algebra K R] :
    Function.Bijective (q.kernelHom R) := by
  constructor
  · intro z w hz
    exact Subtype.ext (q.coroot_injective R (congrArg Subtype.val hz))
  intro y
  have hy : y.val ∈ (q.coroot R).range := by
    rw [q.coroot_range]
    exact centralizer_torus h.reductive q.maximal fun _ =>
      (Subgroup.mem_center_iff.mp (h.isogeny.central R _ y.property) _).symm
  obtain ⟨z,hz⟩ := hy
  exact ⟨⟨z,(q.coroot_ker z).mp (hz.symm ▸ (show π.point y.val = 1 from y.property))⟩,
    Subtype.ext hz⟩

/-- The group isomorphism of the two kernels on arbitrary test rings,
including nonreduced ones. -/
def kernelEquiv (h : SchemeCover π) (R : Type) [CommRing R] [Algebra K R] :
    (scTorusMap d R).ker ≃* (π.point (R := R)).ker :=
  MulEquiv.ofBijective (q.kernelHom R) (q.kernel_bijective h R)

theorem kernel_natural (h : SchemeCover π) (e : R →ₐ[K] S)
    (z : (scTorusMap d R).ker) (w : (scTorusMap d S).ker)
    (hw : w.val = fun i => Units.map e.toRingHom.toMonoidHom (z.val i)) :
    Point.extend e (q.kernelEquiv h R z).val = (q.kernelEquiv h S w).val := by
  change Point.extend e (q.coroot R z.val) = q.coroot S w.val
  rw [q.coroot_natural,hw]

theorem kernel_preimage (h : SchemeCover π) (z : (π.point (R := R)).ker) :
    q.coroot R ((q.kernelEquiv h R).symm z).val = z.val :=
  congrArg Subtype.val ((q.kernelEquiv h R).apply_symm_apply z)

/-- The kernel of the product of the simple coroots is represented by
the ordinary scheme-theoretic fiber of the covering above one. -/
def representation (h : SchemeCover π) : RepresentsKernel d (isoKernel π) where
  point R _ _ x := (q.kernelEquiv h R).symm (kernelPoint π R x)
  bijective R _ _ := (q.kernelEquiv h R).symm.bijective.comp (kernelPoint π R).bijective
  natural := by
    intro R S _ _ _ _ e x
    apply q.coroot_injective S
    rw [← q.coroot_natural,q.kernel_preimage,q.kernel_preimage,kernelPoint_natural]

end Based
end
end PhaseTwo.DerivedCover

