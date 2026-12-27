import PhaseTwo.OrbitFieldMarkedPairTests

/-!
# A uniform finite system of paired representatives

A single finite Galois extension and a torus over it work for all
geometric overfields and all orbits, with the actual integrated curves.
One dense member of this family tests the absolute condition of Theorem D.
-/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
open UpperField

theorem finite_tests :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (n : ℕ) (σ : (splitTorus E n).Hom (G.extendField E)),
        (∀ (D : Type) [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D], SplitMaximal D σ) ∧
        Finite (coneClosures (red.extendField E)) ∧
        ∃ r : Representatives (red.extendField E), r.Universal ∧
          ∃ i : coneClosures (red.extendField E),
            Dense (red.extendField E) (r.point i) ∧ DenseInvol (red.extendField E) (r.partner i) ∧
            Pair (red.extendField E) (r.point i) (r.partner i) ∧
            Canonical (red.extendField E) (r.point i) (r.curve i) ∧
            (Fixes (r.point i) (r.partner i) ↔ DerivedCover.Absolute red) ∧
            (EqualStabilizers (red.extendField E) (r.point i) (r.partner i) ↔ DerivedCover.Absolute red) ∧
            (LineTest (r.point i) (r.curve i) ↔ DerivedCover.Absolute red) ∧
            (coneNumber (red.extendField E) (r.point i) = 0 ↔ DerivedCover.Absolute red) ∧
            (groupNumber (red.extendField E) (r.partner i) = 0 ↔ DerivedCover.Absolute red) := by
  obtain ⟨E,hf,hg,n,σ,hs,hf',r,hu⟩ := fixed_family red
  have hm := hs (AlgebraicClosure E)
  obtain ⟨i,hd,_⟩ := r.dense_label ((SplitField.marked_iff (red.extendField E)
    (L := AlgebraicClosure E)).mpr ⟨n,σ,hm⟩)
  have he : DerivedCover.Absolute (red.extendField E) ↔ DerivedCover.Absolute red :=
    (theoremD_extension E red).out 2 1
  have hh := r.dense_criterion hd
  exact ⟨E,hf,hg,n,σ,hs,hf',r,hu,i,hd,(dense_group _ (r.paired i)).mp hd,
    r.paired i,r.canonical i,(hh.out 2 1).trans he,(hh.out 4 1).trans he,
    (hh.out 5 1).trans he,(hh.out 6 1).trans he,(hh.out 7 1).trans he⟩

end
end PhaseTwo.OrbitFieldMarkedPair
