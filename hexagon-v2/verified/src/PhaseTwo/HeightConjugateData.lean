import PhaseTwo.HeightConjugateTangent

/-! # Transport of the based datum, preserving roots, integral coroots and cascade -/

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

namespace Move
variable (u : Move σ Y) {F : Y.Flag}

theorem reflection {a : F.P} {y : F.Y} (h : F.Coroot a y) :
    (u.flag F).Coroot a y := by
  obtain ⟨he,n,hn⟩ := h
  refine ⟨he,u.points n,fun t => ?_⟩
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  rw [u.flag_chart,← map_inv,← map_mul,← map_mul,hn,← u.flag_chart,map_mul,map_inv,
    cocharacter_map,character_map]

theorem longest {w : F.P ≃ₗ[ℤ] F.P} (h : F.Longest w) : (u.flag F).Longest w := by
  obtain ⟨n,hb,hn⟩ := h
  refine ⟨u.points n,fun g => ?_,fun t => ?_⟩
  · obtain ⟨g,rfl⟩ := u.points.surjective g
    rw [u.flag_plus,← map_inv,← map_mul,← map_mul,u.flag_minus,hb]
  obtain ⟨t,rfl⟩ := (torusMap σ).surjective t
  obtain ⟨z,hz,ha⟩ := hn t
  refine ⟨torusMap σ z,?_,fun a => ?_⟩
  · rw [u.flag_chart,u.flag_chart,← map_inv,← map_mul,← map_mul,hz]
  rw [character_map,character_map,ha]

def data (sep : Y.separating) (d : F.Data) : (u.flag F).Data where
  roots := d.roots
  positive a := (d.positive a).trans (u.positive sep F a).symm
  coroot := d.coroot
  reflection a ha := u.reflection (d.reflection a ha)
  w₀ := d.w₀
  longest := u.longest d.longest
  cascade := d.cascade
  recursion := d.recursion

theorem cocharacter_at (F : Y.Flag) (y : F.Y) (t : Lˣ) :
    (u.flag F).T.τ (cocharacter y (unitMap σ t)) =
      u.points (F.T.τ (cocharacter y t)) := by
  rw [← cocharacter_map,u.flag_chart]

end Move
end PhaseTwo.HeightConjugate
end
