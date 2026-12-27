import SpinDirectScalars

/-!
# Clifford Spin and the fppf cover without a given based group
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford CharTwo.OrbitOpen
attribute [local instance] special_finite tensor_finiteType
variable [CharP K 2] [IsAlgClosed K]

attribute [local instance] finite
variable (K) (hn : 0 < n) (he : alt = true → 2 ≤ n)

include he hn in
theorem scalar_lift {r : R} (hr : r^2 = 1) :
    ∃ x : (group K n alt).Point R, (π K n alt).point x = 1 ∧
      (linear K n alt).rep R x = r • (1 : Mat n R) := by
  obtain ⟨x,hx,hx'⟩ := universal_scalar K hn he
  let u := specialize K (r-1) (deviation K hr)
  have hu : u (unitJet K) = r := by
    rw [unitJet,map_add,map_one,show u _ = _ from specialize_epsilon _ _,add_comm,sub_add_cancel]
  refine ⟨Point.extend u x,by rw [CoverCommutator.extend_point,hx,map_one],?_⟩
  rw [(linear K n alt).natural,hx']
  exact (scalar_map u.toRingHom _).trans (congrArg (· • (1 : Mat n R)) hu)

def axis : Axis (π K n alt) where
  point _ hr := (scalar_lift K hn he hr).choose
  mul hr hs := by
    apply faithful
    rw [map_mul,(scalar_lift K hn he (square_product hr hs)).choose_spec.2,
      (scalar_lift K hn he hr).choose_spec.2,(scalar_lift K hn he hs).choose_spec.2,
      smul_mul_assoc,one_mul,smul_smul]
  natural u _ hr := by
    apply faithful
    rw [(linear K n alt).natural,(scalar_lift K hn he hr).choose_spec.2,
      (scalar_lift K hn he (square_map hr u.toRingHom)).choose_spec.2]
    exact scalar_map u.toRingHom _
  kernel := by
    intro T _ _ x
    constructor
    · intro hx
      obtain ⟨r,hr,hx'⟩ := Axis.scalar (linear K n alt) x hx
      exact ⟨r,hr,faithful ((scalar_lift K hn he hr).choose_spec.2.trans hx'.symm)⟩
    rintro ⟨r,hr,rfl⟩
    exact (scalar_lift K hn he hr).choose_spec.1

def comparison : Identification (axis K hn he) :=
  Classical.choice (identify_model (linear K n alt) (axis K hn he) hn (isogeny K hn he).2
    (isogeny K hn he).1 (reductive K hn he).smooth (full K n alt))

include hn he in
theorem fppf : Fppf (π K n alt).pull.toRingHom :=
  Rep.isogeny_fppf (isogeny K hn he).1

/-- The lift is now over an algebra which is fppf over the original test ring. -/
theorem lift (g : (special K n alt).Point R) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : R →ₐ[K] T), Fppf u.toRingHom ∧
      ∃ z : Spin n alt T, (comparison K hn he).vector z = Point.extend u g :=
  (comparison K hn he).fppf_lift (fppf K hn he) g

include hn he in
theorem intrinsic :
    ∃ Q : (spinFunctor K n alt).Coordinates (ring K n alt), Q.groupScheme = group K n alt ∧
    ∃! p : Q.groupScheme.Hom (special K n alt),
      Conjugation Q p ∧ CentralIsogeny p ∧ Fppf p.pull.toRingHom ∧
        ∀ (T : Type) [CommRing T] [Algebra K T] (x : Q.groupScheme.Point T),
          p.point x = 1 ↔ ∃ r : T, r^2 = 1 ∧
            (readSpin Q x).val = algebraMap T (algebra n alt T) r := by
  let e := comparison K hn he
  exact ⟨_,e.recovered,_,⟨e.conjugates,e.property (fun _ p => CentralIsogeny p)
    (isogeny K hn he).1,by rw [e.represented_pull];exact fppf K hn he,
    fun _ _ _ x => e.represented_kernel x⟩,fun _ h => Conjugation.unique h.1 e.conjugates⟩

#print axioms comparison
#print axioms fppf
#print axioms lift
#print axioms intrinsic

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
