import CharTwo.Manuscript
import CharTwo.ChangeCoordinates
import CharTwo.VertexRadicalFixed

/-!
# The theorems for a represented group-valued functor

The field, group functor and finite type algebra representing the
underlying sets are arbitrary. All three Hopf maps are conclusions of
the reconstruction. The given natural bijections become natural group
isomorphisms. The geometric hypotheses can equivalently be checked over
one algebraic closure using smooth connected normal subgroup schemes.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C L R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Field L] [Algebra K L]

namespace GroupFunctor
variable {F H J : GroupFunctor K}


namespace Coordinates
variable (P : F.Coordinates A) (Q : H.Coordinates B)
    [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem red (h : F.Reductive) : P.groupScheme.Reductive := P.reductive_iff.mp h

theorem intrinsic_iff (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [IsAlgClosed L] : F.Reductive ↔ (P.groupScheme.extendField L).IntrinsicCriterion :=
  P.reductive_iff.trans (P.groupScheme.reductive_iff_intrinsic_closure L)

theorem theoremA (h : F.Reductive) :
    P.groupScheme.EvaluationAndSymbols (P.red h).smooth :=
  (P.red h).evaluation_and_symbols

theorem theoremA_natural (h : F.Reductive) (k : H.Reductive) (v : F.Hom H)
    (e : P.groupScheme.DerivedMaps (P.red h).smooth)
    (d : Q.groupScheme.DerivedMaps (Q.red k).smooth) :
    (P.red h).comparisonActions.Natural (Q.red k).comparisonActions (P.induced Q v) e d :=
  (P.red h).rational_natural (Q.red k) _ e d

theorem theoremA_change (U : F.Coordinates B) (h : F.Reductive)
    (e : P.groupScheme.DerivedMaps (P.red h).smooth)
    (d : U.groupScheme.DerivedMaps (U.red h).smooth) :
    (P.change U).Change e d :=
  (P.change U).change (P.red h) (U.red h) e d

variable [IsAlgClosed K]

theorem theoremB (h : F.Reductive) {r : ℕ} (T : P.groupScheme.Torus r) (ht : T.Maximal)
    (B : Subgroup (P.groupScheme.Point K)) (hb : P.groupScheme.Borel B) (htb : T.τ.range ≤ B) :
    T.WeightsAt (P.red h) ht hb := T.weights_at (P.red h) ht hb htb

theorem all_choices (h : F.Reductive) :
    Nonempty P.groupScheme.Flag ∧ ∀ W : P.groupScheme.Flag, Nonempty W.Data ∧
      ∀ d : W.Data, d.IndexConventions (P.red h) ∧ d.WeightsAndDegrees (P.red h) ∧
        P.groupScheme.extAction_graded.ModuleShift P.groupScheme.extInternal d.D d.D := by
  obtain ⟨w,d⟩ := root_data_existence K P.groupScheme (P.red h)
  exact ⟨w,fun W => ⟨d W,fun t => ⟨t.index_conventions _,t.weights_and_degrees _,
    t.derived_module_shift (P.red h)⟩⟩⟩

end Coordinates
end GroupFunctor
end
end CharTwo


#print axioms CharTwo.GroupFunctor.Coordinates.unique
#print axioms CharTwo.GroupFunctor.Coordinates.homEquiv
#print axioms CharTwo.GroupFunctor.Coordinates.intrinsic_iff
#print axioms CharTwo.GroupFunctor.Coordinates.theoremA
#print axioms CharTwo.GroupFunctor.Coordinates.theoremA_natural
#print axioms CharTwo.GroupFunctor.Coordinates.theoremA_change
#print axioms CharTwo.GroupFunctor.Coordinates.theoremB
#print axioms CharTwo.GroupFunctor.Coordinates.all_choices

