import PhaseTwo.IsotypicSystem
import PhaseTwo.GaloisProjectionRange

/-! # Rational idempotents over the original field indexed by Galois orbits -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {j : J.Isomorphism (H.extendField E)}
open HeightField
variable {R : Type} [CommRing R] [Algebra K R]
namespace Change
open GaloisAction
variable (p : Change j V W) (b : R ≃ₗ[K] M)
variable (d : Columns W I) [Finite I] [FiniteDimensional K E] [IsGalois K E]

def proj (a : (p.system b d).Index) : Module.End K M :=
  b.conj ((p.system b d).projection a)

theorem proj_idem (a : (p.system b d).Index) : (p.proj b d a).comp (p.proj b d a) =
    p.proj b d a := by
  rw [proj,← LinearEquiv.conj_comp,(p.system b d).projection_idem]

theorem proj_orth {a c : (p.system b d).Index} (h : a ≠ c) :
    (p.proj b d a).comp (p.proj b d c) = 0 := by
  rw [proj,proj,← LinearEquiv.conj_comp,(p.system b d).projection_orth h,map_zero]

theorem proj_separate {x y : M} (h : ∀ a, p.proj b d a x = p.proj b d a y) : x = y :=
  b.symm.injective ((p.system b d).projection_separate fun a => b.injective (h a))

omit [IsGalois K E] in
theorem finite_orbits : Finite (p.system b d).Index :=
  Finite.of_surjective _ (p.system b d).index_onto

def space (a : (p.system b d).Index) : Submodule K M := LinearMap.range (p.proj b d a)

theorem space_ne (a : (p.system b d).Index) : p.space b d a ≠ ⊥ := by
  intro h
  apply (p.system b d).projection_nonzero a
  apply b.conj.injective
  rw [map_zero]
  exact LinearMap.range_eq_bot.mp h

theorem spaces :
    iSupIndep (p.space b d) ∧ (⨆ a, p.space b d a) = ⊤ := by
  have := p.finite_orbits b d
  exact GaloisBlock.internal _ (p.proj_idem b d) (p.proj_orth b d) (p.proj_separate b d)
    (fun _ => Set.toFinite _)

theorem proj_action (a : (p.system b d).Index) (u : H.Dual) :
    ((p.system b d).projection a).comp (b.symm.conj (V.action u)) =
      (b.symm.conj (V.action u)).comp ((p.system b d).projection a) := by
  apply GaloisProjection.base_injective E
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,(p.system b d).projection_base]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => p.system_action b d i u x

theorem proj_rational (a : (p.system b d).Index) : V.Intertwines V (p.proj b d a) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  have he := congrArg b.conj (p.proj_action b d a u)
  rw [LinearEquiv.conj_comp,LinearEquiv.conj_comp,LinearEquiv.conj_conj_symm] at he
  exact (LinearMap.congr_fun he x).symm

theorem space_stable (a : (p.system b d).Index) : V.CoeffStable (p.space b d a) := by
  rintro u _ ⟨x,rfl⟩
  exact ⟨_,((Bar.FiniteGroup.intertwines_all _ _ _).mp (p.proj_rational b d a) u x).symm⟩

end Change
end
end PhaseTwo.Isotypic
