import PhaseTwo.CanonicalRationalSections
import CharTwo.VertexSchemeAlgebra
import CharTwo.VertexStageAlgebra

/-!
# Semilinearity of the entire graded canonical module

Both scalar extension on sections and the group action over arbitrary
test algebras preserve the module multiplication, with the corresponding
change of scalars on the cohomology ring.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
open CharTwo.Canonical.Stage

variable {W : G.Representation (sections U D)}

theorem ring_test_mul {S : Type} [CommRing S] [Algebra K S] (X : G.AlgebraAction R)
    (g : G.Point S) (a b : S ⊗[K] R) :
    X.rep.onTest S g (a * b) = X.rep.onTest S g a * X.rep.onTest S g b := by
  have hf (x : S ⊗[K] R) := X.extension_detect (AlgHom.id K S) g x
  have h (x : S ⊗[K] R) :
      TensorProduct.map (AlgHom.id K S).toLinearMap LinearMap.id x = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy]
    | tmul s r => rfl
  rw [← h (a*b),← hf,map_mul,hf,hf,h,h]

theorem inverse_smul (I : Internal U) (hw : Generates w)
    (r : R) (x : sections U D) :
    (hw.sectionsEquiv I).symm (sectionScale (hw.sectionModule I) r x) =
      r * (hw.sectionsEquiv I).symm x := by
  let := hw.sectionModule I
  exact map_smul (hw.moduleEquiv I).symm r x

theorem inverse_extended {S : Type} [CommRing S] [Algebra K S]
    (I : Internal U) (hw : Generates w) (r : S ⊗[K] R) (x : S ⊗[K] sections U D) :
    letI := hw.sectionModule I
    letI := hw.section_tower I
    (hw.sectionsEquiv I).symm.toLinearMap.baseChange S
      (extendedScalar K R S (sections U D) r x) =
      r * (hw.sectionsEquiv I).symm.toLinearMap.baseChange S x := by
  let := hw.sectionModule I
  let := hw.section_tower I
  induction r using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,add_mul]
  | tmul s a =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,mul_add]
    | tmul t x =>
      rw [extendedScalar_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      exact congrArg (fun y => (s*t) ⊗ₜ[K] y) (inverse_smul I hw a x)

theorem sections_smul {S : Type} [CommRing S] [Algebra K S]
    (I : Internal U) (hw : Generates w)
    (hW : W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap)
    (g : G.Point S) (r : S ⊗[K] R) (x : S ⊗[K] sections U D) :
    letI := hw.sectionModule I
    letI := hw.section_tower I
    W.onTest S g (extendedScalar K R S (sections U D) r x) =
      extendedScalar K R S (sections U D) (X.rep.onTest S g r) (W.onTest S g x) := by
  apply Representation.injective_test (K := K) (M := ↥(sections U D)) (N := R) S
    (f := (hw.sectionsEquiv I).symm.toLinearMap) (hw.sectionsEquiv I).symm.injective
  have ht := (Representation.intertwines_test _ _ _).mp hW S g
  rw [← ht,inverse_extended,inverse_extended,ring_test_mul,ht]

theorem sectionsChange_smul {L S : Type} [Field L] [Algebra K L]
    [CommRing S] [Algebra L S] {e : R →+* S} {V : IndexedAlgebra L S ℤ}
    {z : Omega V D p} (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates z) (r : L ⊗[K] R) (x : L ⊗[K] sections U D) :
    letI := hw.sectionModule I
    letI := hw.section_tower I
    sectionsChange h I J hw hz (extendedScalar K R L (sections U D) r x) =
      sectionScale (hz.sectionModule J) (h.equiv r) (sectionsChange h I J hw hz x) := by
  apply (hz.sectionsEquiv J).symm.injective
  rw [inverse_smul,sectionsChange_decode,sectionsChange_decode,inverse_extended,map_mul]

end PhaseTwo.CanonicalField
