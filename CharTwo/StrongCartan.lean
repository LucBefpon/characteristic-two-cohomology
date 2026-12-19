import CharTwo.StrongSloped
import CharTwo.FlagComparison

/-!
# An exhaustive Frobenius operator on every Cartan algebra

Use the chart of the given group with the actual weight lattice.
This includes the empty cascade. The degree normalization and its
perfect pairing will also be used after adjoining the parameter.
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

include red in
theorem cartan_exhaustive :
    ∃ f : d.Cartan →+ d.Cartan, Exhaustive f := by
  let := red.domain
  let := d.cartan_domain red
  let : CharP d.Cartan 2 := CharP.of_ringHom_of_ne_zero (algebraMap K d.Cartan) 2 (by decide)
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have hs : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  have ht := p.cell_stable hs rank.central (p.cartier_stable hs rank.central red.smooth)
  have hu := p.cell_full hs rank.central (fun i => by
    rw [p.full_restrictions hs hr rank.central red.smooth]
    exact Algebra.mem_top)
  have hx := p.cell_small hs rank.central (p.cartier_section hs hr rank.central red.smooth)
  exact ⟨_,ht.exhaustive hu hx⟩

include red in
theorem cartan_strong : Strong d.Cartan := by
  obtain ⟨f,hf⟩ := d.cartan_exhaustive red
  exact hf.strong

include red in
theorem cartan_inputs :
    Algebra.FiniteType K d.Cartan ∧ IsDomain d.Cartan ∧
      d.Expansion ∧ Module.Finite K (d.nabla 0) ∧
      Free.RegularPairing K d.degreePart := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have hs : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  let := p.cartan_finiteType hs rank.central hr
  have b := (d.both red).2
  obtain ⟨e⟩ := b.tate_weights.height
  have hd := (b.cohomological.dimensions red p.expansion e).1.symm.trans b.cohomology_dimension
  exact ⟨inferInstance,d.cartan_domain red,p.expansion,b.cohomological.finite_sections 0,
    p.cartan_pairing hs hr rank.central red.smooth hd⟩

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.AffineGroup.Flag.Data.cartan_exhaustive
#print axioms CharTwo.AffineGroup.Flag.Data.cartan_inputs
