import CharTwo.BarFiniteYonedaAlternate

/-!
# Smallness of the finite sequence quotient

Choosing arbitrary underlying vector spaces puts the sequence type
and its quotient in Type 1. The actual quotient is small by the proved
comparison. We shrink it without restricting any representative or
any diagram. The small copy is suitable for the coordinate-algebra
APIs, which use Type.
-/

namespace CharTwo.AffineGroup
open Bar.Yoneda.Rational Bar.Yoneda.Rational.Extension
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (G : AffineGroup K A) {p q : ℕ}
attribute [local instance] finite_first finite_dist


@[instance_reducible] def finiteYonedaCommRing : CommRing G.FiniteYonedaExt where
  __ := (inferInstance : Ring G.FiniteYonedaExt)
  mul_comm x y := G.finiteYonedaDerived.injective (by rw [map_mul,map_mul]; exact _root_.mul_comm _ _)

attribute [local instance] finiteYonedaCommRing

theorem finiteYoneda_small : Small.{0} G.FiniteYonedaExt :=
  ⟨G.FirstExt,⟨G.finiteYonedaDerived.toEquiv⟩⟩

theorem finiteYonedaDegree_small (q : ℕ) : Small.{0} (G.FiniteYonedaDegree q) :=
  ⟨↥(G.FirstExtq q),⟨G.finiteYonedaDegreeDerived q⟩⟩

attribute [local instance] finiteYoneda_small

def SmallYoneda : Type := Shrink.{0} G.FiniteYonedaExt

def largeYoneda : G.SmallYoneda ≃ G.FiniteYonedaExt := (equivShrink G.FiniteYonedaExt).symm

instance : CommRing G.SmallYoneda := G.largeYoneda.commRing
instance : Algebra K G.SmallYoneda := Equiv.algebra K G.largeYoneda

def expandYoneda : G.SmallYoneda ≃ₐ[K] G.FiniteYonedaExt := Equiv.algEquiv K G.largeYoneda

def smallYonedaDerived : G.SmallYoneda ≃ₐ[K] G.FirstExt :=
  G.expandYoneda.trans G.finiteYonedaDerived

def smallYonedaBar : G.SmallYoneda ≃ₐ[K] G.H := G.expandYoneda.trans G.finiteYonedaBar

def sequenceClass (x : G.FiniteSequence q) : G.SmallYoneda :=
  G.expandYoneda.symm (Graded.incl x.project)

theorem expandYoneda_sequence (x : G.FiniteSequence q) :
    G.expandYoneda (G.sequenceClass x) = Graded.incl x.project := G.expandYoneda.apply_symm_apply _

theorem smallYonedaDerived_sequence (x : G.FiniteSequence q) :
    G.smallYonedaDerived (G.sequenceClass x) = G.finiteYonedaDerived (Graded.incl x.project) :=
  congrArg G.finiteYonedaDerived (G.expandYoneda_sequence x)

theorem smallYonedaBar_sequence (x : G.FiniteSequence q) :
    G.smallYonedaBar (G.sequenceClass x) = x.toAll.value :=
  (congrArg G.finiteYonedaBar (G.expandYoneda_sequence x)).trans (Graded.bar_project x)

theorem sequenceClass_equal (x y : G.FiniteSequence q) :
    G.sequenceClass x = G.sequenceClass y ↔ ∃ r : G.FiniteSequence q, x.Step r ∧ y.Step r := by
  rw [← G.smallYonedaDerived.injective.eq_iff,G.smallYonedaDerived_sequence,G.smallYonedaDerived_sequence]
  exact G.finiteYoneda_equal x y

theorem sequenceClass_product (x : G.FiniteSequence p) (y : G.FiniteSequence q) :
    G.sequenceClass (x.product y) = G.sequenceClass x * G.sequenceClass y := by
  apply G.expandYoneda.injective
  rw [map_mul,G.expandYoneda_sequence,G.expandYoneda_sequence,G.expandYoneda_sequence,Graded.incl_product]

theorem sequenceClass_sum (x y : G.FiniteSequence p) :
    G.sequenceClass (x.sum y) = G.sequenceClass x + G.sequenceClass y := by
  apply G.expandYoneda.injective
  rw [map_add,G.expandYoneda_sequence,G.expandYoneda_sequence,G.expandYoneda_sequence,Graded.incl_sum]

def smallYonedaGrade (q : ℕ) : Submodule K G.SmallYoneda :=
  (G.FiniteYonedaGrade q).comap G.expandYoneda.toLinearMap

theorem smallYonedaGrade_iff (x : G.SmallYoneda) :
    x ∈ G.smallYonedaGrade q ↔ ∃ e : G.FiniteSequence q, G.sequenceClass e = x := by
  change G.expandYoneda x ∈ G.FiniteYonedaGrade q ↔ _
  rw [Graded.grade_rep]
  apply exists_congr
  intro e
  exact (G.expandYoneda_sequence e ▸ G.expandYoneda.injective.eq_iff
    (a := G.sequenceClass e) (b := x))

theorem smallYonedaDerived_degree (q : ℕ) (x : G.SmallYoneda) :
    G.smallYonedaDerived x ∈ G.FirstExtq q ↔ x ∈ G.smallYonedaGrade q := by
  rw [← G.finiteYoneda_degree]
  change G.finiteYonedaDerived (G.expandYoneda x) ∈ _ ↔ G.expandYoneda x ∈ G.FiniteYonedaGrade q
  exact ⟨fun ⟨y,hy,he⟩ => G.finiteYonedaDerived.injective he ▸ hy,fun h => ⟨_,h,rfl⟩⟩

namespace Hom
variable {G} {H : AffineGroup K B} (f : G.Hom H)

def pullSmallYoneda : H.SmallYoneda →ₐ[K] G.SmallYoneda :=
  G.expandYoneda.symm.toAlgHom.comp (f.pullFiniteYoneda.comp H.expandYoneda.toAlgHom)

theorem expand_pullSmallYoneda (x : H.SmallYoneda) :
    G.expandYoneda (f.pullSmallYoneda x) = f.pullFiniteYoneda (H.expandYoneda x) :=
  G.expandYoneda.apply_symm_apply _

theorem pullSmallYoneda_sequence (x : H.FiniteSequence q) :
    f.pullSmallYoneda (H.sequenceClass x) = G.sequenceClass (x.restrict f.first) := by
  apply G.expandYoneda.injective
  rw [expand_pullSmallYoneda,H.expandYoneda_sequence,G.expandYoneda_sequence,pullFiniteYoneda_sequence]

theorem pullSmallYoneda_derived (x : H.SmallYoneda) :
    G.smallYonedaDerived (f.pullSmallYoneda x) = f.pullExt (H.smallYonedaDerived x) :=
  (congrArg G.finiteYonedaDerived (f.expand_pullSmallYoneda x)).trans
    (f.pullFiniteYoneda_derived (H.expandYoneda x))

end Hom

end
end CharTwo.AffineGroup
