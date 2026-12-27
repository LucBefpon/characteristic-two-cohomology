import PhaseTwo.CanonicalAdvanceSupport

/-!
# Extension of a homotopy modulo a subcomplex

Correct the remainder on cycles by a map into the specified injective
submodule. What remains factors across the differential, and injectivity
of the ambient term extends this factor to the next full term.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.Bar CharTwo.Vertex.Injective
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {R : Type} [CommRing R]

variable {X Y Z W : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]

theorem injective_factor (b : Y →ₗ[R] Z) (u : Y →ₗ[R] X) (hx : IsInjectiveModule R X)
    (h : b.ker ≤ u.ker) : ∃ k : Z →ₗ[R] X, ∀ y, k (b y) = u y := by
  let f := (b.ker.liftQ u h).comp b.quotKerEquivRange.symm.toLinearMap
  obtain ⟨k,hk⟩ := hx b.range.subtype Subtype.val_injective f
  refine ⟨k,fun y => ?_⟩
  have he := LinearMap.congr_fun hk (b.quotKerEquivRange (b.ker.mkQ y))
  change k (b y) = b.ker.liftQ u h
    (b.quotKerEquivRange.symm (b.quotKerEquivRange (b.ker.mkQ y))) at he
  rwa [LinearEquiv.symm_apply_apply] at he

theorem advance_of_le (a : X →ₗ[R] Y) (b : Y →ₗ[R] Z) (c : Z →ₗ[R] W)
    (ha : a.range ≤ b.ker) (hb : c.ker ≤ b.range)
    (p : Submodule R Y) (q : Submodule R Z) (hpq : ∀ y ∈ p, b y ∈ q)
    (hp : IsInjectiveModule R p) (hy : IsInjectiveModule R Y)
    (h : Y →ₗ[R] X) (hh : ∀ y, b y = 0 → y - a (h y) ∈ p) :
    ∃ k : Z →ₗ[R] Y, ∀ z, c z = 0 → z - b (k z) ∈ q := by
  let D := LinearMap.id - a.comp h
  let f : b.ker →ₗ[R] p :=
    (D.comp b.ker.subtype).codRestrict p (fun y => hh y.val y.property)
  obtain ⟨T,hT⟩ := hp b.ker.subtype Subtype.val_injective f
  let u := D - p.subtype.comp T
  have hu : b.ker ≤ u.ker := by
    intro y hy
    have he := LinearMap.congr_fun hT ⟨y,hy⟩
    change D y - (T y).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val he.symm)
  obtain ⟨k,hk⟩ := injective_factor b u hy hu
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨y,rfl⟩ := hb (show z ∈ c.ker from hz)
  rw [hk]
  change b y - b (y - a (h y) - (T y).val) ∈ q
  have he : b (a (h y)) = 0 := ha ⟨_,rfl⟩
  rw [map_sub,map_sub,he,sub_zero,sub_sub_cancel]
  exact hpq _ (T y).property

theorem advance (a : X →ₗ[R] Y) (b : Y →ₗ[R] Z) (c : Z →ₗ[R] W)
    (ha : a.range = b.ker) (hb : b.range = c.ker)
    (p : Submodule R Y) (q : Submodule R Z) (hpq : ∀ y ∈ p, b y ∈ q)
    (hp : IsInjectiveModule R p) (hy : IsInjectiveModule R Y)
    (h : Y →ₗ[R] X) (hh : ∀ y, b y = 0 → y - a (h y) ∈ p) :
    ∃ k : Z →ₗ[R] Y, ∀ z, c z = 0 → z - b (k z) ∈ q :=
  advance_of_le a b c ha.le hb.ge p q hpq hp hy h hh

end PhaseTwo.CanonicalField
