import PhaseTwo.HeightCommutantNormalized
import PhaseTwo.HeightCommutantGeometric
import PhaseTwo.GroundSectionExt

/-! # The Cartan commutant over a split field of definition

For any presentation of the height-graded algebra by rational sections, a
linear equivariant operator preserving height acts by a scalar on each
section space. The field may be finite or imperfect.
-/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    {R : Type} [CommRing R] [Algebra K R] {X : G.frobeniusTwist.AlgebraAction R}
    [Algebra.FiniteType K A]
open GroundSection CohomologyHeight HeightGraded HeightField FrobeniusAction

theorem ground_cartan (red : G.Reductive) (h : UpperField.Matches F σ)
    {Z : G.frobeniusTwist.AlgebraAction (GroundSection.Cartan d)}
    (hZ : GroundSection.Translates d Z)
    (T : GroundSection.Cartan d →ₗ[K] GroundSection.Cartan d)
    (hT : Z.rep.Intertwines Z.rep T)
    (hJ : ∀ m x, x ∈ piece d d.height m → T x ∈ piece d d.height m) :
    ∃ c : d.Λ → K, ∀ i x, read d i (T x) = c i • read d i x := by
  obtain ⟨p⟩ := ext_presentation (red.extendField L) d
  obtain ⟨r,hr⟩ := root_structure L _ (red.extendField L) F d
  let u := fromPresentation (H_base red L) p
    (r.sectionData hr (red.extendField L)) (ext_geometric (L := L) red)
  exact commutant red.smooth h u hZ T hT hJ

theorem ground (red : G.Reductive) (h : UpperField.Matches F σ)
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : GroundSection.Isomorphism d X J P)
    (T : R →ₗ[K] R) (hT : X.rep.Intertwines X.rep T)
    (hJ : ∀ m x, x ∈ J m → T x ∈ J m) :
    ∃ c : d.Λ → K, ∀ i x, read d i (p.equiv (T x)) = c i • read d i (p.equiv x) := by
  have he (x : R) : transport p.equiv T (p.equiv x) = p.equiv (T x) := by
    rw [transport_apply,AlgEquiv.symm_apply_apply]
  have hp (m : ℤ) (z : GroundSection.Cartan d) (hz : z ∈ piece d d.height m) :
      transport p.equiv T z ∈ piece d d.height m := by
    obtain ⟨x,rfl⟩ := p.equiv.surjective z
    rw [he,p.row]
    exact hJ _ _ ((p.row m x).mp hz)
  obtain ⟨c,hc⟩ := ground_cartan red h p.translation
    (transport p.equiv T) (transport_intertwines p.rational hT) hp
  exact ⟨c,fun i x => by rw [← he,hc]⟩

end
end PhaseTwo.HeightCommutant
