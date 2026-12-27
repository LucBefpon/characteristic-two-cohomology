import PhaseTwo.OrbitFieldMarkedPairCorrection

/-! Ground descent of the actual integrated line along a cascade. -/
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
open CharTwo.Extension.Splitting
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

include red hs

theorem cascade_line (h : Matches ι e) (hc : ι.ClosedImmersion) (redH : H.Reductive)
    (r : b.CascadeParameters) (hx : H.rsq r.X = 0) :
    ∃ t : TorusPoints L P.rank, localAd (P.T.τ t) r.X ∈ vectors ι ∧
      ∀ z : K, (expPoint redH (scale (tr ⟨r.X,hx⟩ (P.T.τ t)) (algebraMap K L z))).val
        ∈ rational ι := by
  let := redH.domain
  obtain ⟨rank,hd⟩ := root_structure L H redH P b
  obtain ⟨p,hb,he⟩ := r.extend redH
  have hex := hb.lattice rank.central
  have hp := hb.support.signed.positive
  have hw := (hb.longestRepresentative rank.central).involutive
  have himp := hb.longest rank.central
  let fr := buildNCompatFrame p hb hd rank himp
  obtain ⟨t,ht⟩ := simultaneous red hs h hc fr hb.support hd rank
  refine ⟨t,moved_cascade red hs h hc fr hb.support hd hex hw r he ht,fun z => ?_⟩
  have hX := (r.realizes he).2.2 (hb.support.strong p)
  let v : Null H := velocity (p.curve (hb.support.strong p))
  have hv : v = ⟨r.X,hx⟩ := Subtype.ext hX
  have hu : (expPoint redH (scale v (algebraMap K L z))).val =
      correctedPoint hex hp (fr.toRootGroups hb hd rank) (algebraMap K L z) := by
    exact (expPoint_line_X fr redH r hb he hd rank hex hp hw himp
      (hb.conjugates rank.central) _).trans (correctedArc_at _ _ _ _ _ _ _)
  have ht' := mem_moved.mp (moved_corrected red hs h hc fr hb hd rank hex hp hw ht z)
  have hscale : scale (tr v (P.T.τ t)) (algebraMap K L z) =
      tr (scale v (algebraMap K L z)) (P.T.τ t) :=
    Subtype.ext (map_smul (localAd (P.T.τ t)) _ _).symm
  rw [← hv,hscale]
  rw [← hu,← expPoint_equivariant] at ht'
  exact ht'

end
end PhaseTwo.OrbitFieldMarkedPair
