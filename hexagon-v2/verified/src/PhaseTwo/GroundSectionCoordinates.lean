import PhaseTwo.GroundSectionChoice

/-! # Descending evaluation at the identity after one multiplicative normalization -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
variable (p : Model d X Y e)
variable {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
  (hs : UpperField.Matches F σ)
open UpperField

structure Normalization (p : Model d X Y e) where
  t : d.Λ →+ Additive Lˣ
  descend : ∀ (i : d.Λ) (x : R), ∃ k : K,
    algebraMap K L k * (t i).toMul.val = value p i 1 (e x)

include hs in
theorem normalization [Algebra.FiniteType K A] : Nonempty (Normalization p) := by
  obtain ⟨t,ht⟩ := simultaneous p hs
  refine ⟨t,fun i x => ?_⟩
  obtain ⟨u,hu,hm,he⟩ := extract_top p hs x i
  obtain ⟨y,hy,hey⟩ := ht i
  rw [← he,← hey]
  exact ratio p (top p.data hu hm) hy (hey.symm ▸ (t i).toMul.ne_zero)

namespace Normalization
variable {p} (N : Normalization p)

def scale (i : d.Λ) : L := (N.t i).toMul.val

theorem nonzero (i : d.Λ) : N.scale i ≠ 0 := (N.t i).toMul.ne_zero

theorem scale_zero : N.scale 0 = 1 := by rw [scale,map_zero]; rfl

theorem scale_add (i j : d.Λ) : N.scale (i+j) = N.scale i * N.scale j := by
  rw [scale,map_add]
  rfl

def coordinate (i : d.Λ) : R →ₗ[K] K where
  toFun x := (N.descend i x).choose
  map_add' x y := by
    apply (algebraMap K L).injective
    apply mul_right_cancel₀ (N.t i).toMul.ne_zero
    rw [(N.descend i (x+y)).choose_spec,map_add (algebraMap K L),add_mul,(N.descend i _).choose_spec,
      (N.descend i _).choose_spec,map_add,map_add]
  map_smul' k x := by
    apply (algebraMap K L).injective
    apply mul_right_cancel₀ (N.t i).toMul.ne_zero
    rw [(N.descend i _).choose_spec,HeightField.ground_scale p.geo.scalar,map_smul,
      smul_eq_mul,RingHom.id_apply,smul_eq_mul,map_mul,mul_assoc,(N.descend i _).choose_spec]

theorem coord (i : d.Λ) (x : R) :
    algebraMap K L (N.coordinate i x) * N.scale i = value p i 1 (e x) :=
  (N.descend i x).choose_spec

end Normalization
end
end PhaseTwo.GroundSection
