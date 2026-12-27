import CharTwo.DirectB
import CharTwo.TowerCompatibility

/-!
# Direct sums, self-Ext and arbitrary fields

The theorem puts the concrete versions of A and B alongside their
functorial and scalar extension statements. The field corollary has
its own quantifier. B retains the algebraic closure assumption.
-/
namespace CharTwo
open AffineGroup
set_option autoImplicit false

structure DirectStatements : Prop where
  interpretations : VerifiedStatements
  evaluation : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K], Direct.AOver K
  degrees : ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K], Direct.BOver K
  fields : ∀ (K : Type) [Field K] [CharP K 2], Direct.AOver K
  towers : ∀ (K L M : Type) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CharP K 2] [CharP L 2] [CharP M 2]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (h : G.Reductive), TowerCompatibility L M h

theorem directStatements : DirectStatements where
  interpretations := verifiedStatements
  evaluation := Direct.theoremA
  degrees := Direct.theoremB
  fields := Direct.theoremAFields
  towers := by
    intro K L M _ _ _ _ _ _ _ _ _ _ A _ _ _ G h
    exact h.towerCompatibility L M

end CharTwo
#print axioms CharTwo.Direct.theoremA
#print axioms CharTwo.Direct.theoremAFields
#print axioms CharTwo.Direct.theoremB
#print axioms CharTwo.directStatements
