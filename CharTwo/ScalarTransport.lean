import CharTwo.ScalarGroup
import CharTwo.SymbolOrbit

/-!
# Transportability of a polynomial arc of involutions

This condition asks for a reduced parameter algebra carrying a family
of arcs whose specialization agrees with each transported geometric
orbit arc on the original coordinates. One family suffices for both
evaluation at one and the coefficient of degree one.
-/
namespace CharTwo.Scalar
open AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A}

def Transportable (c : (G.extendField L).Arc L) : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (g : L →ₐ[K] R), (∀ t, g t - algebraMap L R t ∈ nilradical R) →
    ∀ x : (G.extendField L).Point L,
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra L S) (_ : IsReduced S)
      (b : (G.extendField L).Arc S) (u : S →ₐ[L] R),
      ∀ a : A, Polynomial.mapAlgHom u (b.family ((1 : L) ⊗ₜ[K] a)) =
        Polynomial.mapAlgHom g ((c.conjugated x).eval ((1 : L) ⊗ₜ[K] a))

end
end CharTwo.Scalar
