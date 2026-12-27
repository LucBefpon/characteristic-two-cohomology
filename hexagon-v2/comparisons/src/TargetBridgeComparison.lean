import TargetBridgeSpec
import QuotAtlasStalkMap

/-! Comparison on every open between locally represented fractions and
the actual common-field section rings of the quotient and product atlas. -/
namespace TargetBridge.Fractions
open TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {Y R : Type} [TopologicalSpace Y] [CommRing R] (p : Y → PrimeSpectrum R)
    (K Q : Type) [Field K] [Field Q] [Algebra K R] [Algebra K Q]
    [Algebra R Q] [IsScalarTower K R Q] [IsFractionRing R Q] {U V : Opens Y}

def atBase (q : PrimeSpectrum R) : Localization.AtPrime q.asIdeal ≃ₐ[K] Base.rings K R Q q := by
  let := (Sections.coord K Q q).toRingHom.toAlgebra
  let : IsScalarTower K R (Base.rings K R Q q) :=
    IsScalarTower.of_algebraMap_eq fun k => ((Sections.coord K Q q).commutes k).symm
  let : IsLocalization.AtPrime (Base.rings K R Q q) q.asIdeal := coord_atPrime q
  exact (IsLocalization.algEquiv q.asIdeal.primeCompl _ (Base.rings K R Q q)).restrictScalars K

theorem on_base (q : PrimeSpectrum R) (a : R) :
    atBase K Q q (algebraMap R _ a) = Sections.coord K Q q a := by
  let := (Sections.coord K Q q).toRingHom.toAlgebra
  let : IsLocalization.AtPrime (Base.rings K R Q q) q.asIdeal := coord_atPrime q
  exact (IsLocalization.algEquiv q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal) (Base.rings K R Q q)).commutes a

theorem clear_iff (q : PrimeSpectrum R) (t : Localization.AtPrime q.asIdeal) (a b : R) :
    t * algebraMap R _ b = algebraMap R _ a ↔
      (atBase K Q q t : Q) * algebraMap R Q b = algebraMap R Q a := by
  rw [← (atBase K Q q).injective.eq_iff, map_mul, on_base, on_base]
  exact Subtype.ext_iff

abbrev model (y : Y) : Subalgebra K Q := Base.rings K R Q (p y)

def toSec (U : Opens Y) : Sec p K U →ₐ[K] Char2Atlas.Sec (model p K Q) U where
  toFun s := ⟨fun x => (atBase K Q (p x.val) (s.val x) : Q), by
    constructor
    · intro x
      obtain ⟨W,m,i,a,b,e⟩ := s.property x
      refine ⟨W,m,i,fun y hy => ?_⟩
      have hb : algebraMap R Q b ≠ 0 := fun h =>
        (e ⟨x.val,m⟩).1 ((IsFractionRing.to_map_eq_zero_iff.mp h).symm ▸ (p x.val).asIdeal.zero_mem)
      apply mul_right_cancel₀ hb
      exact ((clear_iff K Q _ _ _ _).mp (e ⟨y.val,hy⟩).2).trans
        ((clear_iff K Q _ _ _ _).mp (e ⟨x.val,m⟩).2).symm
    · exact fun x => (atBase K Q (p x.val) (s.val x)).property⟩
  map_zero' := sec_ext fun x => congrArg Subtype.val (map_zero (atBase K Q (p x.val)))
  map_one' := sec_ext fun x => congrArg Subtype.val (map_one (atBase K Q (p x.val)))
  map_mul' s t := sec_ext fun x => congrArg Subtype.val
    (map_mul (atBase K Q (p x.val)) (s.val x) (t.val x))
  map_add' s t := sec_ext fun x => congrArg Subtype.val
    (map_add (atBase K Q (p x.val)) (s.val x) (t.val x))
  commutes' k := sec_ext fun x => congrArg Subtype.val ((atBase K Q (p x.val)).commutes k)

theorem toSec_germ (s : Sec p K U) (x : U) :
    germ (model p K Q) x (toSec p K Q U s) = atBase K Q (p x.val) (s.val x) := rfl

theorem toSec_coord (U : Opens Y) (r : R) (x : U) :
    (toSec p K Q U (coord p K U r)).val x = algebraMap R Q r :=
  congrArg Subtype.val (on_base K Q (p x.val) r)

theorem toSec_natural (i : V ≤ U) (s : Sec p K U) :
    restrict i (toSec p K Q U s) = toSec p K Q V (res p K i s) := rfl

#print axioms atBase
#print axioms toSec
#print axioms toSec_germ
#print axioms toSec_natural

end
end TargetBridge.Fractions
