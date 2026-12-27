import CharTwo.StrongCartan
import CharTwo.StrongLocalization
import CharTwo.BarStrong
import CharTwo.DerivedAction

/-!
# Strong F-regularity of the inversion Tate and self-Ext rings

Their height filtrations on inverse scalar twists have the same Cartan
algebra as associated graded. A perfect parameter pairing and splitting
on this algebra transfer separately to each ring.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Vertex
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

open FRegular
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)


theorem HeightIso.strong {R : Type} [CommRing R] [Algebra K R] {X : G.AlgebraAction R}
    (e : d.HeightIso X) (h : G.Reductive) : Strong R := by
  obtain ⟨hf,hd,he,h0,hp⟩ := d.cartan_inputs h
  exact e.comparison.strong d.cartanHeightGrading (he.height_connected h0)
    (he.height_pairing h0 hp) (d.cartan_strong h)

include d red in
theorem strong_rings : Singularities G.H ∧ Singularities G.T := by
  obtain ⟨a,b⟩ := d.both red
  obtain ⟨e⟩ := b.cohomology_weights.height
  obtain ⟨f⟩ := b.tate_weights.height
  let := a.cohomology_ring.domain
  let := a.cohomology_ring.finite
  let := a.tate_ring.domain
  let := a.tate_ring.finite
  exact ⟨⟨a.cohomology_ring.gorenstein,StronglyFRegular.of_affine K
    (Strong.of_equiv (Untwist.of K G.H) (e.strong d red))⟩,
    ⟨a.tate_ring.gorenstein,StronglyFRegular.of_affine K
    (Strong.of_equiv (Untwist.of K G.T) (f.strong d red))⟩⟩

include d red in
theorem strong_ext : Singularities G.FirstExt :=
  Singularities.of_equiv G.barExt.symm.toRingEquiv (d.strong_rings red).1

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.AffineGroup.Flag.Data.strong_rings
#print axioms CharTwo.AffineGroup.Flag.Data.strong_ext
