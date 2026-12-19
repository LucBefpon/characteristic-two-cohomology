import CharTwo.ScalarAction
import CharTwo.BarScalarFirst

/-!
# First-kernel invariants and scalar extension, before Theorem A

For any affine group and a scalar extension of a rational algebra,
invariance is tested coefficient by coefficient. The proof extends
arbitrary test algebras together with their points and then projects
the fixed-function identity onto each coefficient.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Algebra.TensorProduct

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {i : B →+* C} (k : Scalar.Extends K L i) (X : G.AlgebraAction B)
    (Y : (G.extendField L).AlgebraAction C)

theorem first_iff [CharP K 2] {R : Type} [CommRing R] [Algebra L R] [Algebra K R]
    [IsScalarTower K L R] (g : (G.extendField L).Point R) :
    (G.extendField L).InFirst g ↔ G.InFirst (G.restrictPoint L R g) := by
  let _ : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  rw [inFirst_iff,inFirst_iff,← G.extendField_firstIdeal,Ideal.map_le_iff_le_comap]
  rfl

variable (he : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : C →ₐ[L] R) (g : (G.extendField L).Point R),
    k.point (Y.point p g) = X.point (k.point p) (G.restrictPoint L R g))

def firstMap : X.firstInvariants →+* Y.firstInvariants :=
  (i.comp X.firstInvariants.val.toRingHom).codRestrict _
    (fun x => scalar_first k X Y he x.property)

include he in
theorem part_first [CharP K 2] (u : L →ₗ[K] K) {y : C} (hy : y ∈ Y.firstInvariants) :
    k.part u y ∈ X.firstInvariants := by
  intro R _ _ p g hg
  let j : R →ₐ[K] L ⊗[K] R := includeRight
  let q := (Algebra.TensorProduct.map (AlgHom.id L L) p).comp k.equiv.symm.toAlgHom
  let t := (G.restrictPoint L (L ⊗[K] R)).symm (Point.extend j g)
  have hq (b : B) : q (i b) = j (p b) := by
    rw [← k.equiv_one]
    change Algebra.TensorProduct.map _ _ (k.equiv.symm (k.equiv _)) = _
    rw [AlgEquiv.symm_apply_apply,Algebra.TensorProduct.map_tmul]
    rfl
  have ht : G.restrictPoint L _ t = Point.extend j g :=
    (G.restrictPoint L _).apply_symm_apply _
  have hf : (G.extendField L).InFirst t := by
    rw [first_iff,ht]
    intro a
    rw [Point.extend_eval,← map_pow,hg,map_pow,j.commutes]
  have hact (b : B) : Y.point q t (i b) = j (X.point p g b) := by
    have h : k.point q = j.comp p := AlgHom.ext hq
    change k.point (Y.point q t) b = (j.comp (X.point p g)) b
    rw [he,h,ht,X.point_extend]
  let r := Scalar.Extends.original K L R
  exact (k.part_natural r (X.point p g) (Y.point q t) hact u y).symm.trans
    ((congrArg (r.part u) (hy _ q t hf)).trans (k.part_natural r p q hq u y))

theorem first_extends [CharP K 2] : Scalar.Extends K L (firstMap k X Y he) := by
  refine k.subalgebra X.firstInvariants.val Y.firstInvariants.val
    (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h) (fun _ => rfl) ?_
  exact fun u y => ⟨⟨_,part_first k X Y he u y.property⟩,rfl⟩

end
end CharTwo.BarFunctor
