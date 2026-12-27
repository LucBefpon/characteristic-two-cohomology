import PhaseTwo.ManuscriptEarlyLocalArrows
import PhaseTwo.ManuscriptEarlyLocalMap
import CharTwo.Intersection

/-! # Descent of the domain assertion to the actual local ring -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Arrow
open Germ
variable {x : A →ₐ[K] K} {y : B →ₐ[K] K} (a : Arrow x y)

variable [Algebra.FiniteType K A] [IsDomain B]

include a in
theorem domain : IsDomain (RingAt x) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsDomain (RingAt y) := by
    apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Den y)
    exact fun b hb => mem_nonZeroDivisors_of_ne_zero fun he =>
      (show y b ≠ 0 from hb) (he ▸ map_zero y)
  apply Function.Injective.isDomain (germMap a.f a.point)
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨d,b,hd,hb⟩ := numerator x t
  have he := congrArg (germMap a.f a.point) hb
  rw [map_mul,ht,mul_zero,germMap_base] at he
  have h₀ : a.f b = 0 := η_injective y (he.symm.trans (map_zero _).symm)
  obtain ⟨c,hc,h⟩ := krull_intersection_factor (RingHom.ker x)
  have hb' : c * b = b := by
    apply h
    intro r
    rw [← a.point,← a.jet.power_iff,h₀]
    exact Ideal.zero_mem _
  apply (cancel_square x hd).mp
  rw [hb,mul_zero]
  have hu : x (1-c) ≠ 0 := by
    rw [map_sub,map_one,show x c = 0 from hc,sub_zero]
    exact one_ne_zero
  apply (η_unit x hu).mul_right_inj.mp
  rw [← map_mul,sub_mul,one_mul,hb',sub_self,map_zero,mul_zero]

end Arrow

end
end PhaseTwo.Manuscript.Local
