import PhaseTwo.ManuscriptPolynomialVertexBase
import PhaseTwo.ManuscriptOrbitSmoothInvariantRing
import PhaseTwo.ManuscriptOrbitSmoothDimensions
import PhaseTwo.ABDimensionTensor

/-!
# The polynomiality criterion at the vertex

A polynomial algebra has as many generators as its Krull dimension.
For the converse the even-root calculation generates the actual Ext
ring by that many elements. The resulting polynomial presentation has
zero kernel by dimension.
-/

namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.OrbitRank PhaseTwo.ManuscriptOrbit.Smooth
open PhaseTwo.Rep PhaseTwo.Chart MvPolynomial Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}

theorem vertex_iff (red : G.Reductive) (d : F.Data) :
    PolynomialRing G ↔ RootsEven d := by
  have hd := (dimensions red d).2.2.2
  obtain ⟨P⟩ := axes red d
  obtain ⟨hle,he⟩ := dimension_bound red d
  constructor
  · rintro ⟨n,⟨e⟩⟩
    have hn : n = d.D := by
      rw [e.toRingEquiv.ringKrullDim,ABDimension.polynomial_dimension,
        Nat.card_eq_fintype_card,Fintype.card_fin] at hd
      exact Nat.cast_injective hd
    let f := e.symm.toAlgHom
    have hg : ∀ z : G.FirstExt, z ∈ Algebra.adjoin K (Set.range (f ∘ X)) := by
      intro z
      rw [← MvPolynomial.aeval_range,← MvPolynomial.aeval_unique]
      exact e.symm.surjective z
    apply (ext_vertex red d).mp
    refine le_antisymm ?_ (hle.trans (P.ext_bound red).1)
    simpa only [Fintype.card_fin,hn] using
      upper (ManuscriptOrbit.Models.extMark red ⟨0,G.local_rsq_zero⟩) (f ∘ X) hg
  intro h
  have hc := he.mpr (h.orthogonal red)
  obtain ⟨f,hf⟩ := P.generated_ext (red := red) h
  let φ := MvPolynomial.aeval (R := K) f
  have hs : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top,show φ = _ from rfl,MvPolynomial.aeval_range]
    exact top_unique fun x _ => hf x
  have hi : Function.Injective φ := by
    have hsq : Local.Squares φ.toRingHom := fun x => hs (x^2)
    apply Local.injective_of_dim hsq.strict
    rw [ABDimension.polynomial_dimension,Nat.card_eq_fintype_card,Fintype.card_coe,hd,hc]
  let e := AlgEquiv.ofBijective φ ⟨hi,hs⟩
  exact ⟨d.D,⟨e.symm.trans (renameEquiv K
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hc.symm)))⟩⟩

end
end PhaseTwo.ManuscriptPolynomial
