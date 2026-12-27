import TargetBridgeLift
import TargetBridgeSpec

/-! Morphisms from arbitrary affine tests into a chosen affine open.
The map on primes is comap and the pullback on germs respects the specified
coordinates. The latter determines the morphism. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R B Y Z : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [TopologicalSpace Y] [TopologicalSpace Z] {P : LRS K Y} {S : LRS K Z} {U : Opens Y}

namespace Chart
variable (c : Chart P R U)

theorem hom_ext {f g : Hom S P} (m : ∀ z, f.pt z ∈ U) (n : ∀ z, g.pt z ∈ U)
    (e : ∀ z r, f.map z (c.eval ⟨_,m z⟩ r) = g.map z (c.eval ⟨_,n z⟩ r)) : f = g := by
  have eq : f.pt = g.pt := by
    funext z
    have he : c.spec ⟨_,m z⟩ = c.spec ⟨_,n z⟩ := by
      apply PrimeSpectrum.ext
      ext r
      apply not_iff_not.mp
      rw [← c.unit, ← c.unit, ← f.unit z, ← g.unit z, e]
    exact congrArg Subtype.val (c.spec.injective he)
  obtain ⟨p,hp,a,ha,ra⟩ := f
  obtain ⟨q,hq,b,hb,rb⟩ := g
  change p = q at eq
  subst q
  have he : a = b := by
    funext z
    apply AlgHom.ext
    intro s
    obtain ⟨r,d,hd,h⟩ := c.present ⟨p z,m z⟩ s
    have co (t : R) : a z (c.eval ⟨p z,m z⟩ t) = b z (c.eval ⟨p z,m z⟩ t) := e z t
    have un := ((c.unit _ _).mpr hd).map (a z)
    apply un.mul_right_cancel
    rw [← map_mul, h, co, co, ← map_mul, h]
  subst b
  rfl

variable (v : R →ₐ[K] B)

def atTest (p : PrimeSpectrum B) : U := c.spec.symm (comap v.toRingHom p)

def atCoord (K : Type) [Field K] [Algebra K B] (p : PrimeSpectrum B) :
    B →ₐ[K] Localization.AtPrime p.asIdeal := IsScalarTower.toAlgHom K B _

theorem stalk_lift (p : PrimeSpectrum B) :
    ∃! a : P.stalk (c.atTest v p).val →ₐ[K] Localization.AtPrime p.asIdeal,
      IsLocalHom a ∧ ∀ r, a (c.eval (c.atTest v p) r) = atCoord K p (v r) := by
  apply lift_local (c.eval (c.atTest v p)) ((atCoord K p).comp v) _ (c.loc _)
  intro r
  rw [show c.spec (c.atTest v p) = comap v.toRingHom p from c.spec.apply_symm_apply _]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal (v r)

def fromSpec : Hom (Spec K B) P where
  pt p := (c.atTest v p).val
  cont := continuous_subtype_val.comp (c.spec.symm.continuous.comp (continuous_comap _))
  map p := (c.stalk_lift v p).choose
  loc p := (c.stalk_lift v p).choose_spec.1.1
  regular := by
    apply regular_of_coords c.coord ((Fractions.coord (fun x => x) K ⊤).comp v)
      _ _ (fun p => (c.atTest v p).property)
    · exact fun p => (c.stalk_lift v p).choose_spec.1.2
    intro p t
    obtain ⟨r,b,hb,he⟩ := c.present (c.atTest v p) t
    exact ⟨r,b,(c.unit _ _).mpr hb,he⟩

theorem from_mem (p : PrimeSpectrum B) : (c.fromSpec v).pt p ∈ U := (c.atTest v p).property

theorem from_coord (p : PrimeSpectrum B) (r : R) :
    (c.fromSpec v).map p (c.eval ⟨_, c.from_mem v p⟩ r) = atCoord K p (v r) :=
  (c.stalk_lift v p).choose_spec.1.2 r

#print axioms hom_ext
#print axioms fromSpec
#print axioms from_coord

end Chart

namespace Spec

def chart (K R : Type) [Field K] [CommRing R] [Algebra K R] : Chart (Spec K R) R ⊤ where
  spec := {
    toFun := Subtype.val
    invFun := fun p => ⟨p,trivial⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }
  coord := Fractions.coord (fun x => x) K ⊤
  loc x := by
    change @IsLocalization.AtPrime R _ (Localization.AtPrime x.val.asIdeal) _
      (algebraMap R (Localization.AtPrime x.val.asIdeal)).toAlgebra x.val.asIdeal _
    rw [toAlgebra_algebraMap]
    infer_instance

abbrev map (v : R →ₐ[K] B) : Hom (Spec K B) (Spec K R) := (chart K R).fromSpec v

theorem map_pt (v : R →ₐ[K] B) (p : PrimeSpectrum B) :
    (map v).pt p = comap v.toRingHom p := rfl

theorem map_coord (v : R →ₐ[K] B) (p : PrimeSpectrum B) (r : R) :
    (map v).map p (Chart.atCoord K (comap v.toRingHom p) r) = Chart.atCoord K p (v r) :=
  (chart K R).from_coord v p r

#print axioms chart
#print axioms map_coord

end Spec
end
end TargetBridge
