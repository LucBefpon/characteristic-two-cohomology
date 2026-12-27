import CharTwo.UntwistCoaction
import CharTwo.SymbolIndexWeights
import CharTwo.VertexSchemeB

/-!
# Weights before and after inverse scalar change

Both eigenspaces are specified on arbitrary test algebras. Every
weight occurring before the inverse scalar change is twice a
character of the actual torus of G.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct AffineGroup Relative
variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}


namespace AffineGroup.Flag.Data
open CharTwo.Lattice
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} (d : F.Data)
    (X : G.AlgebraAction B) (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep)

theorem schemeWeight_untwist (a : F.P) :
    d.schemeWeight (X.untwist s hf).rep a =
      Untwist.sub (d.schemeWeight X.rep (a+a)) := by
  rw [d.schemeWeight_eq,d.schemeWeight_eq,d.untwist_weight_space X s hf]

theorem schemeWeight_even {a : F.P} {x : B} (hx : x ∈ d.schemeWeight X.rep a) (hne : x ≠ 0)
    (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep) :
    ∃ b : F.P, a = b+b := by
  rw [d.schemeWeight_eq] at hx
  exact d.even_weight X s hf hx hne

end AffineGroup.Flag.Data
end
end CharTwo

