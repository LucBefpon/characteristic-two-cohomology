import CharTwo.BarAlternateTermHom
import CharTwo.BarAlternateAction

/-!
# Resolution independence of the first-kernel self-Ext interpretation

The input can be an arbitrary sequence of injective rational
representations of the Frobenius kernel. In all degrees the literal
kernel modulo image of Hom from the trivial module computes the
homogeneous summand. The multiplication is computed by lifting a
cocycle and composing. The canonical comparison is compatible with
every augmentation-preserving comparison map and with restriction.
-/

namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Alternate Bar.Resolution
open Bar.Yoneda Bar.Yoneda.Extension

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (G : AffineGroup K A) {J : AffineGroup K B}
    (R S : Bar.Alternate.Model G.aug) {p q : ℕ}
attribute [local instance] finite_first finite_dist

attribute [local instance] alternateCommRing

/-- Direct degreewise comparison with the kernel modulo image of
Hom from the trivial module. -/
def alternateTermExt (q : ℕ) : R.TermCohomology q ≃ₗ[K] G.FirstExtq q :=
  (R.termDerived q).trans
    ((G.alternateExt R).toLinearEquiv.ofSubmodules _ _ (G.alternateExt_degree R q)).symm

theorem alternateTermExt_apply (x : R.TermCohomology q) :
    G.alternateExt R (G.alternateTermExt R q x).val = (R.termDerived q x).val :=
  (G.alternateExt R).apply_symm_apply _

theorem alternateTermExt_product (z : R.TermCycles p) (w : R.TermCycles q)
    (F : R.cycles) (hF : R.Raises R F.val p) (he : ∀ c, F.val (R.start c) = (z.val c).val) :
    (G.alternateTermExt R _ (R.termClass _ (R.termPost F hF w))).val =
      (G.alternateTermExt R _ (R.termClass _ z)).val *
      (G.alternateTermExt R _ (R.termClass _ w)).val :=
  (congrArg (G.alternateExt R).symm (R.term_product z w F hF he)).trans
    ((G.alternateExt R).symm.map_mul _ _)

structure AlternateSelfExt : Prop where
  independent : iSupIndep R.grade
  exhaustive : (⨆ q, R.grade q) = ⊤
  grading : ∀ q, (G.FirstExtq q).map (G.alternateExt R).toLinearMap = R.grade q
  composition : ∀ {p q} (z : R.TermCycles p) (w : R.TermCycles q) (F : R.cycles)
    (hF : R.Raises R F.val p), (∀ c, F.val (R.start c) = (z.val c).val) →
    (G.alternateTermExt R _ (R.termClass _ (R.termPost F hF w))).val =
      (G.alternateTermExt R _ (R.termClass _ z)).val *
      (G.alternateTermExt R _ (R.termClass _ w)).val
  lifting : ∀ {q} (z : R.TermCycles q), ∃ F : R.cycles, R.Raises R F.val q ∧
    (∀ c, F.val (R.start c) = (z.val c).val) ∧
    (R.termDerived q (R.termClass q z)).val = R.cls F
  comparison : ∀ (S : Bar.Alternate.Model G.aug), Nonempty (R.Comparison S)
  uniqueness : ∀ (S : Bar.Alternate.Model G.aug) (u v : R.Comparison S),
    R.GradedHomotopic S 0 u.map v.map
  naturality : ∀ (S : Bar.Alternate.Model G.aug) (u : R.Comparison S) {q}
    (T : R.cycles) (D : S.cycles), R.Raises R T.val q → S.Raises S D.val q →
    (R.equiv S (R.cls T) = S.cls D ↔
      R.GradedHomotopic S q (u.map.comp T.val) (D.val.comp u.map))
  extension : ∀ {p q} (x : Extension G.aug p) (y : Extension G.aug q),
    G.alternateExtension R (p+q) (x.product y).project =
      R.product (G.alternateExtension R p x.project) (G.alternateExtension R q y.project)
  rational : RationalIso G.extAction (G.alternateAction R) (G.alternateExt R)
  conjugation : ∀ g : G.Point K, (G.alternateAction R).act g = (conjugate g).pullAlternate R R

theorem alternateSelfExt : G.AlternateSelfExt R where
  independent := grade_independent R
  exhaustive := grade_exhaustive R
  grading := G.alternateExt_degree R
  composition := fun z w F => G.alternateTermExt_product R z w F
  lifting := fun z => R.termLift z
  comparison := R.has_comparison
  uniqueness := fun _ u v => u.graded v
  naturality := fun S u {_} T D => R.equiv_iff_graded S u (F := T) (G := D)
  extension := fun x y => G.alternateExtension_product R x y
  rational := G.alternateAction_rational R
  conjugation := G.alternateAction_field R

theorem allRationalResolutions (I : RationalTerms G.firstGroup) :
    G.AlternateSelfExt I.model := G.alternateSelfExt I.model

namespace Reductive
variable {G} (h : G.Reductive)

def alternateEvaluation : R.Ext ≃ₐ[K] (G.coneAction h.smooth).firstInvariants :=
  (G.alternateExt R).symm.trans h.extEvaluation

def alternateSymbol : G.GrT ≃ₐ[K] R.Ext := h.extSymbol.trans (G.alternateExt R)

theorem alternateEvaluation_apply (x : G.FirstExt) :
    h.alternateEvaluation R (G.alternateExt R x) = h.extEvaluation x :=
  congrArg h.extEvaluation ((G.alternateExt R).symm_apply_apply x)

theorem alternateSymbol_apply (x : G.GrT) :
    h.alternateSymbol R x = G.alternateExt R (h.extSymbol x) := rfl

include h in
theorem alternateRing : RingConclusion K R.Ext := h.ext_ring.transfer (G.alternateExt R)

end Reductive

end
end CharTwo.AffineGroup
