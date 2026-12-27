import PhaseTwo.RepDModuleDescent

/-!
# Descent of central isogenies along arbitrary field extensions
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [CommRing S] [CommRing T]

open _root_.PhaseTwo.Clauses
open Algebra.TensorProduct
variable (L : Type) [Field L] [Algebra K L]

theorem faithful_extension (A : Type) [CommRing A] [Algebra K A] :
    letI : Algebra A (L ⊗[K] A) := rightAlgebra
    Faithful A (L ⊗[K] A) := by
  let : Algebra A (L ⊗[K] A) := rightAlgebra
  let flip : (A ⊗[K] L) ≃ₐ[A] (L ⊗[K] A) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm K A L).toRingEquiv)
      fun a => Algebra.TensorProduct.comm_tmul K a (1 : L)
  exact faithfulOfEquiv flip (faithfulBaseChange A (faithful_of_free (R := K)))

theorem extension_injective (A : Type) [CommRing A] [Algebra K A] :
    Function.Injective (includeRight : A →ₐ[K] L ⊗[K] A) := by
  let : Algebra A (L ⊗[K] A) := rightAlgebra
  have h : Faithful A (L ⊗[K] A) := faithful_extension L A
  exact OrbitOpen.Pure.injective h.pure

abbrev extensionMap (f : A →ₐ[K] B) : L ⊗[K] A →ₐ[L] L ⊗[K] B :=
  Algebra.TensorProduct.map (AlgHom.id L L) f

theorem extensionMap_right (f : A →ₐ[K] B) (a : A) :
    extensionMap L f (1 ⊗ₜ[K] a) = 1 ⊗ₜ[K] f a := Algebra.TensorProduct.map_tmul _ _ _ _

theorem finite_of_extensionMap (f : A →ₐ[K] B) (h : (extensionMap L f).toRingHom.Finite) :
    f.toRingHom.Finite := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra A (L ⊗[K] A) := rightAlgebra
  let : Algebra (L ⊗[K] A) (L ⊗[K] B) := (extensionMap L f).toRingHom.toAlgebra
  let e : ((L ⊗[K] A) ⊗[A] B) ≃ₐ[L ⊗[K] A] (L ⊗[K] B) := coordinateBaseChange L f
  let : Module.Finite (L ⊗[K] A) (L ⊗[K] B) := h
  have hf : Faithful A (L ⊗[K] A) := faithful_extension L A
  exact finite_descend (M := B) hf.pure (Module.Finite.equiv e.symm.toLinearEquiv)

theorem faithful_of_extensionMap (f : A →ₐ[K] B)
    (h : FaithfullyFlat (extensionMap L f).toRingHom) : FaithfullyFlat f.toRingHom := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra A (L ⊗[K] A) := rightAlgebra
  let : Algebra B (L ⊗[K] B) := rightAlgebra
  let : Algebra (L ⊗[K] A) (L ⊗[K] B) := (extensionMap L f).toRingHom.toAlgebra
  let : Algebra A (L ⊗[K] B) := (includeRight.comp f).toRingHom.toAlgebra
  let : IsScalarTower A B (L ⊗[K] B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower A (L ⊗[K] A) (L ⊗[K] B) := IsScalarTower.of_algebraMap_eq
    fun a => (extensionMap_right L f a).symm
  have ha : Faithful A (L ⊗[K] A) := faithful_extension L A
  have hb : Faithful B (L ⊗[K] B) := faithful_extension L B
  exact faithful_descend (faithful_trans ha h) hb.pure

theorem centralIsogeny_of_extension {X : AffineGroup K B} {G : AffineGroup K A}
    {π : X.Hom G} (h : CentralIsogeny (π.scalarExtension L)) : CentralIsogeny π := by
  refine ⟨finite_of_extensionMap L π.pull h.finite,
    faithful_of_extensionMap L π.pull h.faithful,?_⟩
  intro R _ _ x hx
  let D := L ⊗[K] R
  let i : R →ₐ[K] D := includeRight
  let y := (X.restrictPoint L D).symm (Point.extend i x)
  have hy : (π.scalarExtension L).point y = 1 := by
    apply (G.restrictPoint L D).injective
    rw [Hom.scalarExtension_point,show y = _ from rfl,MulEquiv.apply_symm_apply,map_one]
    change Point.extend i (π.point x) = 1
    rw [hx,map_one]
  have hc := Subgroup.mem_center_iff.mp (h.central D y hy)
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨u,hu⟩ := (X.restrictPoint L D).surjective (Point.extend i z)
  have he := congrArg (X.restrictPoint L D) (hc u)
  rw [map_mul,map_mul,hu,show y = _ from rfl,MulEquiv.apply_symm_apply,
    ← map_mul,← map_mul] at he
  exact Point.ext (AlgHom.ext fun b => extension_injective L R (congrArg (fun v => v.eval b) he))

theorem centralIsogeny_extension_iff {X : AffineGroup K B} {G : AffineGroup K A}
    (π : X.Hom G) : CentralIsogeny (π.scalarExtension L) ↔ CentralIsogeny π :=
  ⟨centralIsogeny_of_extension L,centralIsogeny_scalarExtension L⟩

end PhaseTwo.Rep
