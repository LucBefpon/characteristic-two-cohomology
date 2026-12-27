import PhaseTwo.CentralCocycleLift
import PhaseTwo.CentralCocycleReduction
import CharTwo.Main

/-!
# Vanishing of regular scalar two-cocycles on connected reductive groups

Slice the first argument of the cochain after inversion. Its defect as
a one-cocycle in the left regular representation is scalar. At each
positive ordinary Peter–Weyl height this leaves genuine one-cocycles
in costandard modules with trivial multiplicities. Subtracting lifted
coboundaries lowers the bound until the entire family is scalar.
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem split (red : G.Reductive) (c : G.Point K → G.Point K → K)
    (hr : ∃ z : A ⊗[K] A, ∀ x y : G.Point K, c x y = productMap x.eval y.eval z)
    (hc : ∀ x y z, c x y + c (x*y) z = c x (y*z) + c y z) :
    ∃ a : A, ∀ x y : G.Point K, c x y = x.eval a + y.eval a - (x*y).eval a := by
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hn⟩ := root_structure K G red F d
  let q := rank.sectionData hn red
  have hs : ∀ n, Function.Surjective (rows q n) := by
    let : ∀ i, Module.Finite K (G.Induced d.boundedWeights i) := q.finite
    exact q.rows_surjective (rank.spaces hn) rank.central hn red.smooth
  obtain ⟨z,hz⟩ := hr
  obtain ⟨b,n,hb,hreg,he⟩ := tensor_lift q z
  have hd : Defect G b c := lifted_defect q.separates
    (fun g x => (he g x).trans (hz _ _).symm) hc
  obtain ⟨B,hB,hD,h₁⟩ := reduce red q hs n hb hreg hd
  exact scalar_split q h₁ hB hD

end PhaseTwo.CentralCocycle
