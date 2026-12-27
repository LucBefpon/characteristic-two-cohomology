import SpinNeutralCut
import SpinSplitSmooth
import SpinMirrorOrbit
import SpinRankBridge
import PhaseTwo.ManuscriptLateSpReductive

/-!
# A reductive split target from the isometry equations alone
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

open SO (Vec)
attribute [local instance] special_finite finite
variable [CharP K 2]

theorem top_action (g : (special K n alt).Point K) (x : Space n alt K) :
    topPart ((toMatrix g).mulVec x) = (block (toMatrix g)).mulVec (topPart x) := by
  have he := recover (special_test g).1.1.fixed
  conv => lhs; rw [← he,SO.lift_action]
  rfl

def pad (alt : Bool) (v : Vec n K) : Space n alt K := Sum.elim v (fun _ => 0)

def quotientAct (K : Type) [Field K] [CharP K 2] (n : ℕ) (alt : Bool) :
    (special K n alt).Point K →* Module.End K (Vec n K) where
  toFun g := (block (toMatrix g)).mulVecLin
  map_one' := by
    apply LinearMap.ext
    intro v
    change (block _).mulVec (topPart (pad alt v)) = v
    rw [← top_action,map_one,Matrix.one_mulVec]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change (block (toMatrix (g*h))).mulVec (topPart (pad alt v)) =
      (block (toMatrix g)).mulVec ((block (toMatrix h)).mulVec (topPart (pad alt v)))
    rw [← top_action,← top_action,← top_action,Matrix.mulVec_mulVec,map_mul]

theorem quotient_faithful {g : (special K n alt).Point K} (h : quotientAct K n alt g = 1) :
    g = 1 := by
  have he : block (toMatrix g) = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.one_mulVec]
    exact LinearMap.congr_fun h v
  have hr : row (toMatrix g) = 0 := by
    funext i
    have hz := (equations_of_preserves (special_test g).1.1).null i
    rw [column,he,← Matrix.mulVec_single_one,Matrix.one_mulVec,SO.quad_single,zero_add] at hz
    exact eq_zero_of_pow_eq_zero hz
  apply toMatrix_injective
  rw [map_one,← recover (special_test g).1.1.fixed,he,hr,SO.lift_one]

variable [IsAlgClosed K]

theorem full (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :
    Full K n alt :=
  component_full ((ambient K n alt).separating_of_smooth (smooth K n alt))

theorem domain (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :
    IsDomain (SpecialCoord K n alt) :=
  component_domain ((ambient K n alt).separating_of_smooth (smooth K n alt))

theorem reductive (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hn : 0 < n)
    (he : alt = true → 2 ≤ n) : (special K n alt).Reductive := by
  let := domain K n alt
  apply Residual.reductive
  intro U hU hu
  let ρ := quotientAct K n alt
  let f := ρ.comp U.subtype
  obtain ⟨m,hm⟩ := Vertex.unipotent_exponent (special K n alt)
  have hf (u : U) : f u ^ (2^m : ℕ) = 1 := by
    change ρ u.val ^ _ = 1
    rw [← map_pow,hm _ (hu _ u.property),map_one]
  let : Nonempty (Letter n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,hv,hfix⟩ := Symbol.unipotent_fixed hf
  apply (Subgroup.eq_bot_iff_forall U).mpr
  intro u h
  apply quotient_faithful
  apply fixes_spanning_orbit (x := pad alt v) he hv
  intro g hg
  obtain ⟨y,rfl⟩ := (field_range g).mpr hg
  rw [top_action]
  change ρ u (ρ y v) = ρ y v
  have hm : y⁻¹ * u * y ∈ U := by simpa only [inv_inv] using hU.conj_mem _ h y⁻¹
  have hh : ρ (y⁻¹*u*y) v = v := hfix ⟨_,hm⟩
  have hh' := congrArg (ρ y) hh
  rw [← mul_apply_eq_comp,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    map_mul,mul_apply_eq_comp] at hh'
  exact hh'

#print axioms full
#print axioms domain
#print axioms reductive

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
