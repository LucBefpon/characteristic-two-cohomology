import TargetBridgeFieldTest

/-! Evaluate the actual pullback at a field test over the generic point.
First compare the localization map on every germ. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS Char2Atlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R L Q Y : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra K L] [Field Q] [Algebra K Q] [Algebra R Q]
    [IsScalarTower K R Q] [IsFractionRing R Q]
    [TopologicalSpace Y] {P : LRS K Y}

theorem Fractions.eval_field (u : R →ₐ[K] L) (j : Q →+* L)
    (e : ∀ r, j (algebraMap R Q r) = u r) (z : PrimeSpectrum L)
    (t : Localization.AtPrime (comap u.toRingHom z).asIdeal) :
    (Spec.map u).map z t =
      Chart.atCoord K z (j (Fractions.atBase K Q (comap u.toRingHom z) t)) := by
  let q := comap u.toRingHom z
  let a : Localization.AtPrime q.asIdeal →+* Localization.AtPrime z.asIdeal :=
    ((Spec.map u).map z).toRingHom
  let b : Localization.AtPrime q.asIdeal →+* Q :=
    (Base.rings K R Q q).val.toRingHom.comp (Fractions.atBase K Q q).toRingEquiv.toRingHom
  have eq : a = ((Chart.atCoord K z).toRingHom.comp j).comp b := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    have hb : b (algebraMap R _ r) = algebraMap R Q r :=
      congrArg Subtype.val (Fractions.on_base K Q q r)
    exact (Spec.map_coord u z r).trans
      (congrArg (Chart.atCoord K z) ((congrArg j hb).trans (e r)).symm)
  exact DFunLike.congr_fun eq t

namespace Generic
variable (g : Generic P) {f : Hom (Spec K R) P} {u : R →ₐ[K] L} {v : g.E →ₐ[K] L}

theorem field_value (j : Q →+* L) (ej : ∀ r, j (algebraMap R Q r) = u r)
    (e : f.comp (Spec.map u) = g.test v) {V : Opens Y} (s : P.obj V)
    (x : preimage f.cont V) :
    j ((f.onSections Q V s).val x) = v (g.sheaf.gen ⟨f.pt x.val,x.property⟩ s) := by
  let : IsDomain R := Function.Injective.isDomain (algebraMap R Q) (IsFractionRing.injective R Q)
  let z : PrimeSpectrum L := ⊥
  let q := comap u.toRingHom z
  have pt : f.pt q = g.η := congrArg (fun t => Hom.pt t z) e
  have m := generic_mem g.point (U := V) ⟨f.pt x.val,x.property⟩
  have n : f.pt q ∈ V := pt.symm ▸ m
  let y : preimage f.cont V := ⟨q,n⟩
  have eq : (f.onSections Q V s).val y = (Fractions.atBase K Q q
      (f.map q (P.germ n s)) : Q) :=
    congrArg Subtype.val (f.onSections_germ Q q n s)
  rw [constant_field (f.onSections Q V s) x y,eq]
  apply (Chart.atCoord K z).injective
  exact (Fractions.eval_field u j ej z (f.map q (P.germ n s))).symm.trans
    (Hom.of_eq e z n m s)

#print axioms Fractions.eval_field
#print axioms field_value

end Generic
end
end TargetBridge
