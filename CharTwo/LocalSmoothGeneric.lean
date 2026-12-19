import CharTwo.LocalSmoothCorrection

/-!
# The generic point of a square-zero thickening

Localizing at the kernel gives a square-zero extension of the
fraction field. The perfect ground field supplies a section of
this extension through the field lifting theorem.
-/

namespace CharTwo.Local.Thickening
noncomputable section
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [IsDomain A] (p : R →ₐ[K] A)

local instance : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p

abbrev Den : Submonoid R := (RingHom.ker p).primeCompl
abbrev Generic := Localization (Den p)
abbrev toGen := IsScalarTower.toAlgHom K R (Generic p)

theorem den_ne (s : Den p) : p s ≠ 0 := s.property

def reduction : Generic p →ₐ[K] FractionRing A :=
  IsLocalization.liftAlgHom (M := Den p)
    (f := (IsScalarTower.toAlgHom K A (FractionRing A)).comp p) fun s =>
    isUnit_iff_ne_zero.mpr (by
      change algebraMap A (FractionRing A) (p s) ≠ 0
      intro he
      apply den_ne p s
      exact IsFractionRing.injective A (FractionRing A) (he.trans (map_zero _).symm))

theorem reduction_base (a : R) :
    reduction p (algebraMap R (Generic p) a) = algebraMap A (FractionRing A) (p a) := by
  rw [reduction,IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
  rfl

theorem reduction_surj (hp : Function.Surjective p) : Function.Surjective (reduction p) := by
  intro x
  obtain ⟨⟨b,s⟩,hb⟩ := IsLocalization.surj (nonZeroDivisors A) x
  obtain ⟨a,rfl⟩ := hp b
  obtain ⟨r,hr⟩ := hp s.val
  let t : Den p := ⟨r,show p r ≠ 0 by rw [hr];exact nonZeroDivisors.coe_ne_zero s⟩
  refine ⟨IsLocalization.mk' (Generic p) a t,?_⟩
  apply (IsLocalization.map_units (FractionRing A) s).mul_right_cancel
  change _ = x * algebraMap A (FractionRing A) s.val
  rw [show x * algebraMap A (FractionRing A) s.val = _ from hb,← hr,
    ← reduction_base,← map_mul,IsLocalization.mk'_spec,reduction_base]

theorem reduction_small (hz : Small p) : Small (reduction p) := by
  intro x y hx hy
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj (Den p) x
  obtain ⟨⟨b,t⟩,hb⟩ := IsLocalization.surj (Den p) y
  have hzero (a : R) (z : Generic p) (s : Den p) (he : z * algebraMap R (Generic p) s.val =
      algebraMap R (Generic p) a) (hh : reduction p z = 0) : p a = 0 := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [← reduction_base,← he,map_mul,hh,zero_mul,map_zero]
  have h := hz a b (hzero a x s ha hx) (hzero b y t hb hy)
  apply ((IsLocalization.map_units (Generic p) s).mul (IsLocalization.map_units (Generic p) t)).mul_right_cancel
  change x * y * (algebraMap R (Generic p) s.val * algebraMap R (Generic p) t.val) = _
  dsimp only at ha hb
  rw [mul_mul_mul_comm,ha,hb,← map_mul,h,map_zero,zero_mul]

theorem generic_section [CharP K 2] [IsAlgClosed K] (hp : Function.Surjective p) (hz : Small p) :
    ∃ w : A →ₐ[K] Generic p, ∀ a, reduction p (w a) = algebraMap A (FractionRing A) a := by
  obtain ⟨w,hw⟩ := Symbol.FieldLift.lift
    (fun c : K => IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2))
    (reduction_surj p hp) (reduction_small p hz) (AlgHom.id K (FractionRing A))
  exact ⟨w.comp (IsScalarTower.toAlgHom K A _),fun a => DFunLike.congr_fun hw (algebraMap A _ a)⟩

end
end CharTwo.Local.Thickening
