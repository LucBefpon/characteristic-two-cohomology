import TargetBridgeAffineMap

/-! Use the residue field of the actual stalk for field-valued tests.
Two charts through a point give maps to this same field. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K Y Z R L : Type} [Field K] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : LRS K Y} {S : LRS K Z} [CommRing R] [Algebra K R] [Field L] [Algebra K L]
    {U : Opens Y} {y : Y}

def fieldPoint (u : P.stalk y →ₐ[K] L) (hu : IsLocalHom u) : Hom (Spec K L) P where
  pt _ := y
  cont := continuous_const
  map p := (Chart.atCoord K p).comp u
  loc p := by
    constructor
    intro s h
    apply hu.map_nonunit
    apply isUnit_iff_ne_zero.mpr
    intro he
    change IsUnit (Chart.atCoord K p (u s)) at h
    rw [he, map_zero] at h
    exact not_isUnit_zero h
  regular V s := by
    by_cases m : y ∈ V
    · exact ⟨Fractions.coord (fun x => x) K _ (u (P.germ m s)), fun _ _ => rfl⟩
    exact ⟨0, fun _ h => (m h).elim⟩

theorem Chart.field_point (c : Chart P R U) (m : y ∈ U)
    (u : P.stalk y →ₐ[K] L) (hu : IsLocalHom u) :
    c.fromSpec (u.comp (c.eval ⟨y,m⟩)) = fieldPoint u hu := by
  apply c.hom_ext (c.from_mem _) (fun _ => m)
  exact fun p r => c.from_coord (u.comp (c.eval ⟨y,m⟩)) p r

abbrev kappa (P : LRS K Y) (y : Y) := IsLocalRing.ResidueField (P.stalk y)

def residue (P : LRS K Y) (y : Y) : P.stalk y →ₐ[K] kappa P y := IsScalarTower.toAlgHom K _ _

theorem residue_local (P : LRS K Y) (y : Y) : IsLocalHom (residue P y) :=
  ⟨fun a ha => (IsLocalRing.residue_ne_zero_iff_isUnit a).mp (isUnit_iff_ne_zero.mp ha)⟩

theorem residue_zero (P : LRS K Y) (y : Y) (a : P.stalk y) :
    residue P y a = 0 ↔ a ∈ IsLocalRing.maximalIdeal (P.stalk y) :=
  IsLocalRing.residue_eq_zero_iff a

def canonicalPoint (P : LRS K Y) (y : Y) : Hom (Spec K (kappa P y)) P :=
  fieldPoint (residue P y) (residue_local P y)

theorem Chart.residue_point (c : Chart P R U) (m : y ∈ U) :
    c.fromSpec ((residue P y).comp (c.eval ⟨y,m⟩)) = canonicalPoint P y :=
  c.field_point m _ (residue_local P y)

theorem Chart.residue_comap (c : Chart P R U) (m : y ∈ U) :
    comap ((residue P y).comp (c.eval ⟨y,m⟩)).toRingHom ⊥ = c.spec ⟨y,m⟩ := by
  have eq := congrArg (fun f : Hom (Spec K (kappa P y)) P => f.pt ⊥) (c.residue_point m)
  have he : c.atTest ((residue P y).comp (c.eval ⟨y,m⟩)) ⊥ = ⟨y,m⟩ := Subtype.ext eq
  exact (c.spec.apply_symm_apply _).symm.trans (congrArg c.spec he)

#print axioms fieldPoint
#print axioms Chart.residue_point
#print axioms Chart.residue_comap

end
end TargetBridge
