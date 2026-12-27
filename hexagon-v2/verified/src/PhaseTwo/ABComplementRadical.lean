import PhaseTwo.ABComplementIdentity

/-! # A cocharacter parabolic and its contracting radical as group functors -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep
variable {ρ : (splitTorus K 1).Hom G}


def parabolicOver (ρ : (splitTorus K 1).Hom G) (R : Type) [CommRing R] [Algebra K R] :
    Subgroup (G.Point R) where
  carrier := {w | ∃ y, LimitOver ρ w y}
  one_mem' := ⟨1,LimitOver.one ρ R⟩
  mul_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.mul k⟩
  inv_mem' := by
    rintro _ ⟨_,h⟩
    exact ⟨_,h.inv⟩

def radical (ρ : (splitTorus K 1).Hom G) (R : Type) [CommRing R] [Algebra K R] :
    Subgroup (G.Point R) where
  carrier := {w | LimitOver ρ w 1}
  one_mem' := LimitOver.one ρ R
  mul_mem' := fun h k => by
    simpa only [one_mul] using!
      (show LimitOver ρ _ 1 from h).mul (show LimitOver ρ _ 1 from k)
  inv_mem' := fun h => by simpa only [inv_one] using! (show LimitOver ρ _ 1 from h).inv

theorem radical_le : radical ρ R ≤ parabolicOver ρ R := fun _ h => ⟨1,h⟩

theorem radical_extend (h : w ∈ radical ρ R) (f : R →ₐ[K] S) :
    Point.extend f w ∈ radical ρ S := by
  simpa only [map_one] using! (show LimitOver ρ w 1 from h).extend f

theorem parabolic_extend (h : w ∈ parabolicOver ρ R) (f : R →ₐ[K] S) :
    Point.extend f w ∈ parabolicOver ρ S :=
  ⟨_,h.choose_spec.extend f⟩

theorem LimitOver.ratio (h : LimitOver ρ w a) (k : LimitOver ρ w' a) :
    w*w'⁻¹ ∈ radical ρ R := by
  simpa only [mul_inv_cancel] using! h.mul k.inv

theorem LimitOver.move (h : LimitOver ρ w w') (ha : a ∈ radical ρ R) :
    LimitOver ρ (a⁻¹*w*a) w' := by
  have k : LimitOver ρ a 1 := ha
  simpa only [inv_one,one_mul,mul_one] using (k.inv.mul h).mul k

theorem radical_normal (ha : a ∈ parabolicOver ρ R) (hw : w ∈ radical ρ R) :
    a*w*a⁻¹ ∈ radical ρ R := by
  obtain ⟨b,hb⟩ := ha
  simpa only [mul_one,mul_inv_cancel] using! (hb.mul (show LimitOver ρ w 1 from hw)).mul hb.inv

theorem radical_ground [Infinite K] (T : G.Torus r) (η : Lattice r) :
    radical (ray T η) K = T.rising η := by
  apply Subgroup.ext
  intro x
  exact limit_ground.trans limit_one_iff

theorem parabolic_ground [Infinite K] (T : G.Torus r) (η : Lattice r) :
    parabolicOver (ray T η) K = parabolic T η :=
  Subgroup.ext fun _ => exists_congr fun _ => limit_ground

def projection (ρ : (splitTorus K 1).Hom G) (R : Type) [CommRing R] [Algebra K R] :
    parabolicOver ρ R →* G.Point R where
  toFun v := (show ∃ b, LimitOver ρ v.val b from v.property).choose
  map_one' := Exists.choose_spec (show ∃ b, LimitOver ρ (1 : G.Point R) b from
      (parabolicOver ρ R).one_mem) |>.unique (LimitOver.one ρ R)
  map_mul' a b := Exists.choose_spec (show ∃ v, LimitOver ρ (a.val*b.val) v from
      (parabolicOver ρ R).mul_mem a.property b.property) |>.unique
    ((show ∃ v, LimitOver ρ a.val v from a.property).choose_spec.mul
      (show ∃ v, LimitOver ρ b.val v from b.property).choose_spec)

theorem projection_spec (v : parabolicOver ρ R) : LimitOver ρ v.val (projection ρ R v) :=
  (show ∃ b, LimitOver ρ v.val b from v.property).choose_spec

theorem projection_fixed (v : parabolicOver ρ R) :
    ABReview.Centralizes ρ (projection ρ R v) := (projection_spec v).fixed

theorem projection_kernel (v : parabolicOver ρ R) :
    projection ρ R v = 1 ↔ v.val ∈ radical ρ R :=
  ⟨fun he => (show LimitOver ρ v.val 1 from he ▸ projection_spec v),fun h => (projection_spec v).unique h⟩

theorem projection_natural (v : parabolicOver ρ R) (f : R →ₐ[K] S) :
    Point.extend f (projection ρ R v) =
      projection ρ S ⟨Point.extend f v.val,parabolic_extend v.property f⟩ :=
  ((projection_spec v).extend f).unique (projection_spec _)

end
end PhaseTwo.ABComplement
