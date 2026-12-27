import PhaseTwo.IsotypicModel
import PhaseTwo.GaloisBlockDirect

/-! # The Galois system of the isotypic projectors -/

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
variable (d : Columns W I)

def projector (i : I) : Module.End E (E ⊗[K] R) :=
  (p.model b).symm.conj (d.p i)

theorem projector_apply (i : I) (x : E ⊗[K] R) :
    p.model b (p.projector b d i x) = d.p i (p.model b x) := by
  rw [projector,LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

theorem projector_central (σ : E ≃ₐ[K] E) (i k : I) :
    ∃ c : E, (p.projector b d k).comp (conjugate σ (p.projector b d i)) =
      c • p.projector b d k := by
  obtain ⟨c,hc⟩ := d.scalar _ (p.transform_rational b σ (d.rational i))
    (p.transform_central b σ (d.central i)) k
  refine ⟨c,(p.model b).conj.injective ?_⟩
  rw [LinearEquiv.conj_comp,map_smul,projector,LinearEquiv.conj_conj_symm]
  exact hc

variable [Finite I]

def system : GaloisBlock.System K E R I where
  pr := p.projector b d
  idem i := by rw [projector,← LinearEquiv.conj_comp,d.idem]
  disjoint h := by rw [projector,projector,← LinearEquiv.conj_comp,d.orth h,map_zero]
  nonzero i := fun h => d.nonzero i ((p.model b).symm.conj.injective (h.trans (map_zero _).symm))
  separate {x y} h := (p.model b).injective (d.separate fun i =>
    (p.projector_apply b d i x).symm.trans
      ((congrArg (p.model b) (h i)).trans (p.projector_apply b d i y)))
  finite _ := Set.toFinite _
  diagonal := p.projector_central b d

theorem system_apply (i : I) (x : E ⊗[K] R) :
    p.model b ((p.system b d).pr i x) = d.p i (p.model b x) :=
  p.projector_apply b d i x

theorem system_zero (i : I) (x : E ⊗[K] R) :
    (p.system b d).pr i x = 0 ↔ d.p i (p.model b x) = 0 := by
  rw [← p.system_apply]
  exact ((p.model b).map_eq_zero_iff).symm

theorem system_action (i : I) (u : H.Dual) (x : E ⊗[K] R) :
    (p.system b d).pr i ((b.symm.conj (V.action u)).baseChange E x) =
      (b.symm.conj (V.action u)).baseChange E ((p.system b d).pr i x) := by
  apply (p.model b).injective
  rw [p.system_apply,← p.model_action,← p.model_action,p.system_apply]
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp (d.rational i) _ _).symm

end Change
end
end PhaseTwo.Isotypic
