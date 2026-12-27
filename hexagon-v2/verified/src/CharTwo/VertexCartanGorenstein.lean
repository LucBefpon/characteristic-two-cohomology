import CharTwo.VertexHeightResidue
import CharTwo.VertexCartan

/-!
# One Cartan pairing suffices for both algebras

The parameters of the internal grading have positive height. Hence
the Koszul change of parameters applies to the height grading as
well. This removes the independent height pairing hypothesis from
the self-injective dimension of the Tate algebra.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open Vertex
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem degree_positive_height [Infinite K] (q : ℤ) (x : d.Cartan) (hq : 0 < q)
    (hx : d.degreePart q x) : d.cartanHeightGrading.proj 0 x = 0 := by
  apply Indexed.ext
  intro i
  change (Indexed.project d.cartanFamily (fun j => d.height j.val) 0 x).val.coeff i = 0
  rw [Indexed.coeff_project]
  split
  · next hi =>
      have := d.degree_le_height i
      exact hx i (by omega)
  rfl

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K d.Cartan]

theorem Expansion.height_pairing [IsDomain d.Cartan] (hex : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) (hp : Free.RegularPairing K d.degreePart) :
    Free.ResiduePairing K d.heightPart :=
  hp.change_grading d.cartanDegreeGrading d.cartanHeightGrading (hex.degree_connected hf)
    (hex.height_connected hf) degree_positive_height

namespace CohomologicalComparison

variable [Algebra.FiniteType K A] {s : G.Smooth} (hc : d.CohomologicalComparison s)
include hc

theorem tate_gorenstein (h : G.Reductive) (hex : d.Expansion)
    (et : d.HeightIso (G.tateUntwist s)) (hp : Free.RegularPairing K d.degreePart) :
    Gorenstein G.T := by
  let := d.cartan_domain h
  have hf : Module.Finite K (d.nabla 0) := hc.finite_sections 0
  exact gorenstein_equiv (Untwist.of K G.T)
    (et.comparison.gorenstein_from_residue d.cartanHeightGrading
      (hex.height_connected hf) (hex.height_pairing hf hp))

theorem both_gorenstein_of_degree (h : G.Reductive) (hex : d.Expansion)
    (et : d.HeightIso (G.tateUntwist s)) (hp : Free.RegularPairing K d.degreePart) :
    Gorenstein G.H ∧ Gorenstein G.T := by
  let := d.cartan_domain h
  exact ⟨hc.gorenstein h (hex.degree_connected (hc.finite_sections 0)) hp,
    hc.tate_gorenstein h hex et hp⟩

end CohomologicalComparison
end CharTwo.AffineGroup.Flag.Data
