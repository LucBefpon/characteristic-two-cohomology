import PhaseTwo.DRefineFlag
import CharTwo.SymbolPairLattices

/-! # Transport of the Cartan matrix, including when the covering kernel is inseparable -/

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
variable {B : Type} [CommRing B] [Algebra K B] {Y : AffineGroup K B}
    {F : G.Flag} {J : Y.Flag} {u : G.Isomorphism Y}
    (c : u.Alignment F J) (d : F.Data) (b : J.Data)


def nodes : Node b ≃ Node d :=
  Equiv.subtypeEquiv c.e.toEquiv (fun a => by
    change a ∈ simpleRoots b.roots ↔ c.e a ∈ simpleRoots d.roots
    rw [← c.simpleRoots d b]
    refine ⟨fun ha => Finset.mem_image_of_mem c.e ha,fun ha => ?_⟩
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp ha
    exact c.e.injective e ▸ hz)

variable [IsAlgClosed K]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem entries (i j : Node b) :
    cartan d (nodes c d b i) (nodes c d b j) = cartan b i j := by
  change Lattice.pair (c.e i.val) (d.coroot (c.e j.val)) =
    Lattice.pair i.val (b.coroot j.val)
  rw [c.coroot d b (node_root j),c.pair]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem off_entries (i j : Node b) :
    off d (nodes c d b i) (nodes c d b j) = off b i j := by
  simp only [off,entries, (nodes c d b).injective.eq_iff]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem row_sum (i : Node b) :
    (∑ j, off d (nodes c d b i) j) = ∑ j, off b i j := by
  rw [← Equiv.sum_comp (nodes c d b) (off d (nodes c d b i))]
  exact Finset.sum_congr rfl fun j _ => off_entries c d b i j

omit [CharP K 2] [Algebra.FiniteType K A] in
include c in
theorem row_bound : RowBound d ↔ RowBound b := by
  refine ⟨fun h i => (row_sum c d b i).symm.trans_le (h _),fun h i => ?_⟩
  obtain ⟨i,rfl⟩ := (nodes c d b).surjective i
  exact (row_sum c d b i).trans_le (h _)

include c in
theorem type_transport [Algebra.FiniteType K B] (red : G.Reductive) (redY : Y.Reductive) :
    TypeAC d ↔ TypeAC b := by
  let := red.domain
  let := redY.domain
  obtain ⟨r,n⟩ := root_structure K G red F d
  obtain ⟨r',n'⟩ := root_structure K Y redY J b
  rw [← rowBound_iff_typeAC (r.spaces n).support, ← rowBound_iff_typeAC (r'.spaces n').support]
  exact row_bound c d b

end
end PhaseTwo.DRefine
