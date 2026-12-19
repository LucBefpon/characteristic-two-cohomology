import CharTwo.SchemeHeight
import CharTwo.UntwistWeights
import CharTwo.CharacterSeries

/-!
# Weights and degrees with the change of scalars kept explicit

The action of the relative twist is characterized by pullback. Its
transport to G is characterized on test algebras, and all weights in
the original algebra are even in the given character lattice.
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} (d : F.Data)
    (X : G.AlgebraAction B) (Z : G.AlgebraAction (Untwist K B))

structure InverseScalar : Prop where
  action : ∃! Y : G.frobeniusTwist.AlgebraAction B,
    X.Over Y G.relativeFrobenius (AlgHom.id K B) ∧
    (∀ b : B, G.untwistTensor B (Z.ρ (Untwist.of K B b)) = Untwist.of K _ (Y.ρ b)) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (g : G.frobeniusTwist.Point S),
      Z.point (Untwist.forward p) (G.untwistPoint S g) = Untwist.forward (Y.point p g)
  even : ∀ (a : F.P) (x : B), x ∈ d.schemeWeight X.rep a → x ≠ 0 → ∃ b : F.P, a = b+b
  half : ∀ a : F.P, d.schemeWeight Z.rep a = Untwist.sub (d.schemeWeight X.rep (a+a))
  height_change : ∀ m : ℤ, d.W Z.rep m = Untwist.sub (d.W X.rep (2*m))
  height : ∀ m : ℤ, IsGreatest (d.belowHeight Z.rep m) (d.W Z.rep m)

theorem inverse_scalar (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep) :
    d.InverseScalar X (X.untwist s hf) where
  action := X.untwist_factor s hf
  even := fun _ _ hx hn => d.schemeWeight_even X hx hn s hf
  half := d.schemeWeight_untwist X s hf
  height_change := d.untwist_height X s hf
  height := d.W_greatest_scheme _ (G.separating_of_smooth s)

variable (h : G.Reductive)

structure FormalCharacters : Prop where
  tate : d.InverseScalar G.tateAction (G.tateUntwist h.smooth)
  cup : d.InverseScalar G.cupAction (G.cupUntwist h.smooth)
  ext : d.InverseScalar G.extAction (G.extUntwist h.smooth)
  exponent : ∀ i : d.Λ, (d.charDegree i : ℤ) = Lattice.pair i.val (∑ b ∈ d.cascade, d.coroot b)
  finite : Formal.LocallyFinite d.charDegree
  cup_formula : Formal.sum (d.cupChar h) id Formal.locallyFinite_id =
    Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h)
  ext_formula : Formal.sum (d.extChar h) id Formal.locallyFinite_id =
    Formal.sum (d.nablaChar h) d.charDegree (d.charDegree_finite h)

theorem formal_characters : d.FormalCharacters h :=
  ⟨d.inverse_scalar G.tateAction h.smooth (G.tate_factors h.smooth),
    d.inverse_scalar G.cupAction h.smooth (G.cup_factors h.smooth),
    d.inverse_scalar G.extAction h.smooth
      ((G.extAction.frobenius_factor_iff h.smooth).mpr (G.extAction_frobenius h.smooth)),
    d.charDegree_eq h,d.charDegree_finite h,d.cup_character_series h,d.character_series h⟩

end AffineGroup.Flag.Data

def FormalCharacters : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A) (h : G.Reductive)
    (F : G.Flag) (d : F.Data), d.FormalCharacters h

theorem formalCharacters : FormalCharacters := by
  intro K _ _ _ A _ _ _ G h F d
  exact d.formal_characters h

end
end CharTwo


#print axioms CharTwo.AffineGroup.Flag.Data.schemeWeight_even
#print axioms CharTwo.AffineGroup.Flag.Data.W_greatest_scheme
#print axioms CharTwo.AffineGroup.AlgebraAction.untwist_points_iff
#print axioms CharTwo.formalCharacters
