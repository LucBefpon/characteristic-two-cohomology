import PhaseTwo.HeightConjugateAction

/-! # Transporting a torus chart and its two marked Borels -/

noncomputable section
namespace PhaseTwo.HeightConjugate

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Geometric
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L B A : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra L B] [CommRing A] [Algebra K A]
    {σ : L ≃ₐ[K] L} {G : AffineGroup K A} {Y : AffineGroup L B} {r : ℕ}


def unitMap (σ : L ≃ₐ[K] L) : Lˣ →* Lˣ :=
  Units.map σ.toAlgHom.toRingHom.toMonoidHom

def torusMap (σ : L ≃ₐ[K] L) : TorusPoints L r ≃* TorusPoints L r where
  toFun t i := unitMap σ (t i)
  invFun t i := unitMap σ.symm (t i)
  left_inv t := funext fun i => Units.ext (σ.symm_apply_apply (t i))
  right_inv t := funext fun i => Units.ext (σ.apply_symm_apply (t i))
  map_mul' x y := funext fun i => map_mul (unitMap σ) (x i) (y i)

theorem character_map (σ : L ≃ₐ[K] L) (a : Lattice r) (t : TorusPoints L r) :
    character a (torusMap σ t) = unitMap σ (character a t) := by
  rw [character,character,map_prod]
  exact Finset.prod_congr rfl fun i _ => (map_zpow (unitMap σ) (t i) (a i)).symm

theorem cocharacter_map (σ : L ≃ₐ[K] L) (a : Lattice r) (t : Lˣ) :
    torusMap σ (cocharacter a t) = cocharacter a (unitMap σ t) :=
  funext fun i => map_zpow (unitMap σ) t (a i)

namespace Move
variable (u : Move σ Y)

def chart (T : Y.Torus r) : TorusPoints L r →* Y.Point L :=
  u.points.toMonoidHom.comp (T.τ.comp (torusMap σ).symm.toMonoidHom)

theorem chart_map (T : Y.Torus r) (t : TorusPoints L r) :
    u.chart T (torusMap σ t) = u.points (T.τ t) := by
  change u.points (T.τ ((torusMap σ).symm _)) = _
  rw [MulEquiv.symm_apply_apply]

theorem chart_range (T : Y.Torus r) : (u.chart T).range = u.homeo.sub T.τ.range := by
  apply Subgroup.ext
  intro x
  obtain ⟨g,rfl⟩ := u.points.surjective x
  rw [u.mem_sub]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
    rw [u.chart_map] at ht
    exact ⟨t,u.points.injective ht⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,u.chart_map T t⟩

def torus (T : Y.Torus r) : Y.Torus r where
  τ := u.chart T
  closed := by rw [u.chart_range]; exact u.homeo.closed T.closed
  regular a := by
    obtain ⟨b,rfl⟩ := u.coeff.surjective a
    obtain ⟨S,c,h⟩ := T.regular b
    refine ⟨S,σ ∘ c,fun t => ?_⟩
    obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
    rw [u.chart_map,u.eval,h,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,character_map]
    rfl
  coordinates i := by
    obtain ⟨a,ha⟩ := T.coordinates i
    refine ⟨u.coeff a,fun t => ?_⟩
    obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
    rw [u.chart_map,u.eval,ha]
    rfl

theorem torus_range (T : Y.Torus r) : (u.torus T).τ.range = u.homeo.sub T.τ.range :=
  u.chart_range T

theorem maximal {T : Y.Torus r} (h : T.Maximal) : (u.torus T).Maximal := by
  intro n S hs
  rw [u.torus_range] at hs ⊢
  have hr : (u.symm.torus S).τ.range = u.homeo.sub.symm S.τ.range :=
    u.symm.torus_range S
  have e := h (u.symm.torus S) (by rw [hr]; exact u.homeo.sub.le_symm_apply.mpr hs)
  rw [← e,hr,OrderIso.apply_symm_apply]

abbrev flag (F : Y.Flag) : Y.Flag where
  rank := F.rank
  T := u.torus F.T
  maximal := u.maximal F.maximal
  plus := u.homeo.sub F.plus
  minus := u.homeo.sub F.minus
  positive := u.homeo.borel F.positive
  negative := u.homeo.borel F.negative
  opposite := by rw [← map_inf,F.opposite,u.torus_range]

theorem flag_chart (F : Y.Flag) (t : TorusPoints L F.rank) :
    (u.flag F).T.τ (torusMap σ t) = u.points (F.T.τ t) := u.chart_map _ _

theorem flag_plus (F : Y.Flag) (x : Y.Point L) :
    u.points x ∈ (u.flag F).plus ↔ x ∈ F.plus := u.mem_sub _ _

theorem flag_minus (F : Y.Flag) (x : Y.Point L) :
    u.points x ∈ (u.flag F).minus ↔ x ∈ F.minus := u.mem_sub _ _

end Move
end PhaseTwo.HeightConjugate
end
