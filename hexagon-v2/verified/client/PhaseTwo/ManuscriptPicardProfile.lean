import PhaseTwo.ManuscriptPicardCharacters

/-!
# Characters on the inverse image of the scheme stabilizer

The commutator with the representative points into the translation
subgroup. Its coordinate map is injective by the already verified
equations for the translation subgroup. In particular characters
are detected on the inverse image of the stabilizer.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

namespace Label
variable (m : Mark red redY π x y F w)

def lift : (T m).Point (fiber red π x).Coord :=
  ⟨Ideal.kerLiftAlg (Z red redY π x y).eval⟩

theorem lift_inj : Function.Injective (lift m).eval :=
  Ideal.kerLiftAlg_injective (Z red redY π x y).eval

theorem lift_incl : m.equations.incl.point (lift m) = Z red redY π x y := rfl

theorem lift_mul : MultiplicativePoint (source red π x) (lift m) := by
  intro R _ _ u v
  apply m.equations.immersion.injective
  rw [map_mul]
  exact (central_fiber red m.isogeny x m.related).multiplicative R u v

def profile : X m →* (fiber red π x).Coord where
  toFun χ := (lift m).eval χ.val.val
  map_one' := map_one (lift m).eval
  map_mul' _ _ := map_mul (lift m).eval _ _

theorem profile_injective : Function.Injective (profile m) :=
  fun _ _ h => charExt (lift_inj m h)

theorem profile_mul (χ : X m) :
    (source red π x).GroupLike (profile m χ) :=
  (lift_mul m).group (character_group χ)

theorem profile_image (χ : X m) : ∃ a, (Z red redY π x y).eval a = profile m χ := by
  obtain ⟨a,ha⟩ := m.equations.immersion χ.val.val
  exact ⟨a,congrArg (lift m).eval ha⟩

theorem profile_restrict (i : F.P) :
    profile m (restrict m i) = (Z red redY π x y).eval (F.T.charLift i) := rfl

theorem square (χ : X m) : χ*χ = 1 := by
  apply profile_injective m
  have h : lift m * lift m = 1 := by
    apply m.equations.immersion.injective
    rw [map_mul,map_one,lift_incl]
    exact (central_fiber red m.isogeny x m.related).square (expPoint redY y).property
  rw [map_mul,map_one]
  change (lift m).eval χ.val.val * (lift m).eval χ.val.val = _
  rw [← (character_group χ).eval_mul,h,(character_group χ).eval_one]

theorem inverse_char (χ : X m) : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (square m χ)

def eig (χ : X m) (a : A) : Prop :=
  co (fiber red π x).incl a = profile m χ ⊗ₜ[K] a

theorem eig_mul {χ ψ : X m} {a b : A} (ha : eig m χ a) (hb : eig m ψ b) :
    eig m (χ*ψ) (a*b) := by
  unfold eig at *
  rw [map_mul,ha,hb,tmul_mul_tmul,map_mul]

theorem eig_one (a : A) :
    eig m 1 a ↔ ∃ c : orbit_normal red x, π.pull c.val = a := by
  rw [eig,map_one,← fixed_iff_co]
  exact fixed_iff red m.isogeny x a

theorem eig_slice {χ : X m} {a : A} (ha : eig m χ a)
    (μ : (fiber red π x).Coord →ₗ[K] K) :
    project (fiber red π x).incl μ a = μ (profile m χ) • a := by
  rw [project,LinearMap.comp_apply,AlgHom.toLinearMap_apply,ha,slice_tmul]

end Label
end PhaseTwo.ManuscriptPicard
