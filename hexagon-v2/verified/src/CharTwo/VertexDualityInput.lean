import CharTwo.VertexDualityLocal
import CharTwo.FlagComparison

/-!
# Producing the normalization before using a canonical shift

For nonempty roots use the proved comparison with the Cartan algebra and
its degree pairing. For a torus use the scalar presentation over the
polynomial ring on the empty family.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Canonical Canonical.Ambient
set_option autoImplicit false
variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

include red in
theorem cup_normalization : Normalization G.cupGrading d.D ∧ IsDomain G.H := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  by_cases hn : d.roots.Nonempty
  · let p := rank.ordinary red hr
    have hs : p.parameters.RootSpaces := rank.ordinary_spaces red hr
    have hn' : p.representative.n = p.parameters.n := rfl
    let := p.cartan_finiteType hs rank.central hr
    have hb := rank.residual red hr
    have hd := p.dimension_of_roots hs hr hn' red hn rank.central hb
    have hp := p.cartan_pairing hs hr rank.central red.smooth hd
    let strong := hs.support.strong p.parameters
    obtain ⟨a,ha,hc⟩ := p.parameters.commuting_cascade hs.support hn
    obtain ⟨l,hi⟩ := p.parameters.separate hs.support hr
    have ht := (p.comparison strong hn' red hp ha hi rank.central hc hb).1
    have cmp := ht.cohomological (p.dilates strong).scales
    obtain ⟨n,σ,B,hσ,hB,w,u,v,Q,hD,b,τ,he,hw⟩ := cmp.symmetric_basis red p.expansion hp
    have ht' : d.D = Fintype.card σ := by exact_mod_cast hd.symm.trans hD
    exact ⟨⟨n,σ,B,hσ,hB,w,u,v,b,τ,Q,ht',he,hw⟩,cmp.domain red⟩
  have h := rank.toral red (Finset.not_nonempty_iff_eq_empty.mp hn)
  let := (F.T.theoremA h red.smooth).cohomology_ring.domain
  have hf := F.T.cup_scalar h (G.separating_of_smooth red.smooth)
  have Q := scalar_presentation (H := Vertex.Duality.Degree G.cupGrading) hf G.cupGrading.one
  refine ⟨⟨1,Empty,Unit,inferInstance,inferInstance,fun _ => 0,fun _ => 0,fun _ => 1,(),
    Equiv.refl _,Q,?_,by simp,fun _ => rfl⟩,inferInstance⟩
  simp [h.dimension]

include d red in
theorem adjoint_characters : CharacterFree G ∧ CentralTrivial G.cupAction := by
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  let B := p.representative.bigCell (p.parameters.contracts p.positive) p.dense
  exact ⟨p.parameters.trivial_character B red,fun _ hz => cup_central B hz⟩

end
end CharTwo.AffineGroup.Flag.Data
