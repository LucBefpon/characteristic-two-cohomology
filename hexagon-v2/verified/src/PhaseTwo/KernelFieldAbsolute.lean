import PhaseTwo.KernelFieldTest
import PhaseTwo.KernelFieldDense
import PhaseTwo.DExtension

/-! # Theorem D (3) over arbitrary, possibly imperfect, characteristic-two fields -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) {x : Null G} {y : Invol G} (hp : Pair red x y)

include hp in
theorem dense_iff (hd : Dense red x) : Fixes x y ↔ DerivedCover.Absolute red := by
  let L := AlgebraicClosure K
  have hp' := (pair_extend L red x y).mpr hp
  have hd' := (dense_geometric red L x).mp hd
  rw [← fixes_extend L red x y,fixes_closed _ _ _ hp',single_point_iff _ hd',
    CharTwo.PhaseTwo.AC.independent_iff_typeACEtaleCover,absolute_closed_iff L red]

include hp in
theorem of_absolute (ha : DerivedCover.Absolute red) : Fixes x y := by
  let L := AlgebraicClosure K
  have hp' := (pair_extend L red x y).mpr hp
  have he := ((theoremD (red.extendField L)).out 4 3).mp ((absolute_closed_iff L red).mpr ha)
  rw [← fixes_extend L red x y,fixes_closed _ _ _ hp']
  exact (DLine.nonzero_scalar _ _ one_ne_zero).mp
    (fun v hv => by rw [DLine.at_scalar]; exact he _ _ hv 1)

theorem closed_iff (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] :
    DerivedCover.Absolute red ↔
      ∀ x y, Pair (red.extendField L) x y → Fixes x y := by
  constructor
  · intro h _ _ hxy
    exact of_absolute _ hxy (((theoremD_extension L red).out 1 2).mp h)
  intro h
  obtain ⟨x,y,hp,hd⟩ := exists_dense (red.extendField L)
  exact ((theoremD_extension L red).out 2 1).mp
    ((dense_iff _ hp hd).mp (h x y hp))

theorem all_iff :
    DerivedCover.Absolute red ↔
      ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] (x y),
        Pair (red.extendField L) x y → Fixes x y := by
  constructor
  · exact fun h L _ _ _ _ _ hxy => of_absolute _ hxy (((theoremD_extension L red).out 1 2).mp h)
  exact fun h => (closed_iff red (AlgebraicClosure K)).mpr (h _)

theorem all_tests_iff :
    DerivedCover.Absolute red ↔
      ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] (x y),
        Pair (red.extendField L) x y → FixesOnTests x y := by
  rw [all_iff]
  simp only [← fixes_tests]

theorem all_stabilizers_iff :
    DerivedCover.Absolute red ↔
      ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] (x y),
        Pair (red.extendField L) x y → EqualStabilizers (red.extendField L) x y := by
  rw [all_iff]
  exact ⟨fun h L _ _ _ x y hxy => ((tests _ hxy).out 1 6).mp (h L x y hxy),
    fun h L _ _ _ x y hxy => ((tests _ hxy).out 6 1).mp (h L x y hxy)⟩

theorem dense_extension_iff (L : Type) [Field L] [Algebra K L] [CharP L 2]
    {x : Null (G.extendField L)} {y : Invol (G.extendField L)}
    (hp : Pair (red.extendField L) x y) (hd : Dense (red.extendField L) x) :
    Fixes x y ↔ DerivedCover.Absolute red :=
  (dense_iff _ hp hd).trans ((theoremD_extension L red).out 2 1)

theorem one_dense (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] :
    ∃ x y, Pair (red.extendField L) x y ∧ Dense (red.extendField L) x ∧
      (Fixes x y ↔ DerivedCover.Absolute red) := by
  obtain ⟨x,y,hp,hd⟩ := exists_dense (red.extendField L)
  exact ⟨x,y,hp,hd,dense_extension_iff red L hp hd⟩

end
end PhaseTwo.KernelField
