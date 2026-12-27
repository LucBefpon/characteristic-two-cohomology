import CharTwo.BarFiniteYoneda
import CharTwo.BarFiniteYonedaResolved
import CharTwo.BarAlternate

/-!
# Finite rational Yoneda and Hom models for first kernels

A finite sequence class, an ordinary cocycle class for any finite
injective resolution and a homogeneous derived endomorphism determine
each other. Both products are computed on finite representatives.
The comparisons commute with restriction along arbitrary morphisms.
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


abbrev FiniteFirstResolution := FiniteResolution G.firstGroup

def finiteFirstResolution : G.FiniteFirstResolution := FiniteResolution.normalized G.firstGroup

theorem finiteYoneda_degree_symm (q : ℕ) :
    (G.FirstExtq q).map G.finiteYonedaDerived.symm.toLinearMap = G.FiniteYonedaGrade q := by
  rw [← G.finiteYoneda_degree]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (G.finiteYonedaDerived.symm_apply_apply y).symm ▸ hy
  exact fun hx => ⟨_,⟨x,hx,rfl⟩,G.finiteYonedaDerived.symm_apply_apply x⟩

theorem finiteYoneda_independent : iSupIndep G.FiniteYonedaGrade := by
  have h := iSupIndep.map_orderIso (Submodule.orderIsoMapComap G.finiteYonedaDerived.symm.toLinearEquiv)
    G.firstExt_independent
  have e : (Submodule.orderIsoMapComap G.finiteYonedaDerived.symm.toLinearEquiv) ∘ G.FirstExtq =
      G.FiniteYonedaGrade := funext G.finiteYoneda_degree_symm
  rwa [e] at h

theorem finiteYoneda_exhaustive : (⨆ n, G.FiniteYonedaGrade n) = ⊤ := by
  have e : (fun n => (G.FirstExtq n).map G.finiteYonedaDerived.symm.toLinearMap) =
      G.FiniteYonedaGrade := funext G.finiteYoneda_degree_symm
  rw [← e,← Submodule.map_iSup,G.firstExt_exhaustive,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr G.finiteYonedaDerived.symm.surjective

theorem finiteYoneda_internal : DirectSum.IsInternal G.FiniteYonedaGrade :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    G.finiteYoneda_independent G.finiteYoneda_exhaustive

theorem finiteYoneda_degree_val (x : G.FiniteYonedaDegree q) :
    (G.finiteYonedaDegreeDerived q x).val = G.finiteYonedaDerived (Graded.incl x) := rfl

theorem finiteYoneda_extensionClass (x : G.FiniteYonedaDegree q) :
    G.finiteYonedaDegreeDerived q x = G.extensionClass q (G.finiteYonedaClasses q x) := by
  apply Subtype.ext
  rw [G.finiteYoneda_degree_val,G.extensionClass_val,finiteYonedaDerived,AlgEquiv.trans_apply]
  exact congrArg G.yonedaDerived (Graded.all_incl x)

variable (I : G.FiniteFirstResolution)

theorem finite_alternate : G.AlternateSelfExt I.model :=
  G.allRationalResolutions I.all

def finiteHomExt (q : ℕ) : I.Cohomology q ≃ₗ[K] G.FirstExtq q :=
  (I.cohomologyEquiv q).trans (G.alternateTermExt I.model q)

theorem finiteHomExt_apply (x : I.Cohomology q) :
    G.alternateExt I.model (G.finiteHomExt I q x).val = I.toEnd q x :=
  G.alternateTermExt_apply I.model (I.cohomologyEquiv q x)

theorem finiteHomExt_yoneda (x : G.FiniteYonedaDegree q) :
    G.finiteHomExt I q (I.yoneda q x) = G.finiteYonedaDegreeDerived q x := by
  apply Subtype.ext
  apply (G.alternateExt I.model).injective
  rw [G.finiteHomExt_apply,G.finiteYoneda_degree_val,I.yoneda_incl]
  rfl

theorem finiteHomExt_product (x : I.Cohomology p) (y : I.Cohomology q) :
    (G.finiteHomExt I (p+q) (I.product x y)).val =
      (G.finiteHomExt I p x).val * (G.finiteHomExt I q y).val := by
  apply (G.alternateExt I.model).injective
  exact (G.finiteHomExt_apply I (I.product x y)).trans
    ((I.toEnd_product x y).trans
      ((congrArg₂ (· * ·) (G.finiteHomExt_apply I x) (G.finiteHomExt_apply I y)).symm.trans
        ((G.alternateExt I.model).map_mul _ _).symm))

theorem finiteHomExt_lift (z : I.cocycles p) (w : I.cocycles q) (T : I.Shift p)
    (hT : I.Lifts T z) :
    (G.finiteHomExt I (p+q) (I.cls (p+q) (I.post T w))).val =
      (G.finiteHomExt I p (I.cls p z)).val * (G.finiteHomExt I q (I.cls q w)).val := by
  exact (congrArg (fun a => (G.finiteHomExt I (p+q) a).val) (I.product_lift z w T hT).symm).trans
    (G.finiteHomExt_product I _ _)

theorem firstExtq_finite (q : ℕ) : Module.Finite K (G.FirstExtq q) := by
  let _ := G.finiteFirstResolution.cohomology_finite q
  exact Module.Finite.of_surjective _ (G.finiteHomExt G.finiteFirstResolution q).surjective

namespace Hom
variable {G} {H : AffineGroup K B} (f : G.Hom H) (J : H.FiniteFirstResolution)

theorem pullFiniteHom (x : J.Cohomology q) :
    (G.finiteHomExt I q (FiniteResolution.pull f.first J I q x)).val =
      f.pullExt (H.finiteHomExt J q x).val := by
  apply (G.alternateExt I.model).injective
  exact (G.finiteHomExt_apply I _).trans
    ((FiniteResolution.pull_derived f.first J I x).trans
      ((congrArg (f.pullAlternate I.model J.model) (H.finiteHomExt_apply J x)).symm.trans
        (f.pullAlternate_ext I.model J.model _)))

theorem pullFiniteHom_class (T : FiniteResolution.Comparison f.first J I) (z : J.cocycles q) :
    (G.finiteHomExt I q (I.cls q (T.onCycle z))).val =
      f.pullExt (H.finiteHomExt J q (J.cls q z)).val := by
  exact (congrArg (fun a => (G.finiteHomExt I q a).val)
    (FiniteResolution.pull_class f.first J I T z).symm).trans (f.pullFiniteHom I J _)

end Hom

end
end CharTwo.AffineGroup
