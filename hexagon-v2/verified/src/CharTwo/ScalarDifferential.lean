import CharTwo.ScalarQuotient

/-!
# Scalar extension of cohomology and the zero scheme of the differential

The proof takes coefficients of cycles and of boundaries directly. It
works in all characteristics and does not require a grading. The sole
extra assumption for the reduced cone is reducedness after extension.
-/
namespace CharTwo.Scalar
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K L A B : Type} [Field K] [Field L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    (D : Differential K A) (E : Differential L B)
    (i : A →+* B) (he : ∀ a, i (D.d a) = E.d (i a))

def mapCycles : D.cycles →+* E.cycles :=
  (i.comp D.cycles.val.toRingHom).codRestrict E.cycles.toSubring <| by
    intro z
    change E.d (i z.val) = 0
    rw [← he,D.d_cycle,map_zero]

theorem mapCycles_val (z : D.cycles) : (mapCycles D E i he z).val = i z.val := rfl

def mapH : D.H →+* E.H :=
  Ideal.Quotient.lift D.boundaries (E.cls.toRingHom.comp (mapCycles D E i he)) <| by
    rintro z ⟨a,ha⟩
    apply E.cls_eq_zero_iff.mpr
    exact ⟨i a,(he a).symm.trans (congrArg i ha)⟩

theorem mapH_cls (z : D.cycles) : mapH D E i he (D.cls z) = E.cls (mapCycles D E i he z) := rfl

namespace Extends
variable [Algebra K L] {i} (h : Extends K L i)

include he
theorem part_d (u : L →ₗ[K] K) (x : B) :
    h.part u (E.d x) = D.d (h.part u x) := by
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  have hsm (c : L) (x : B) : E.d (c • x) = c • E.d x := map_smul E.d.toLinearMap c x
  have hsn (c : K) (x : A) : D.d (c • x) = c • D.d x := map_smul D.d.toLinearMap c x
  exact Finset.sum_congr rfl fun _ _ => by rw [hsm,← he,h.part_smul,h.part_smul,hsn]

include h
theorem cycles : Extends K L (mapCycles D E i he) := by
  refine h.subalgebra D.cycles.val E.cycles.val
    (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h) (fun _ => rfl) ?_
  intro u z
  refine ⟨⟨h.part u z.val,?_⟩,rfl⟩
  rw [D.mem_cycles,← h.part_d D E he,E.d_cycle,map_zero]

theorem part_cycle (u : L →ₗ[K] K) (z : E.cycles) :
    ((h.cycles D E he).part u z).val = h.part u z.val :=
  ((h.cycles D E he).part_natural h D.cycles.val E.cycles.val (fun _ => rfl) u z).symm

theorem cohomology : Extends K L (mapH D E i he) := by
  refine (h.cycles D E he).quotient D.cls E.cls D.cls_surjective E.cls_surjective
    (fun _ => rfl) ?_
  intro u z hz
  obtain ⟨x,hx⟩ := E.cls_eq_zero_iff.mp hz
  refine D.cls_eq_zero_iff.mpr ⟨h.part u x,?_⟩
  rw [h.part_cycle,← hx,h.part_d D E he]

theorem equations : D.equations.map i = E.equations :=
  h.values D.d.toLinearMap E.d.toLinearMap he

def coneMap : D.Cone →+* E.Cone := Scalar.reduction i (h.equations D E he)

theorem coneMap_restrict (a : A) :
    h.coneMap D E he (D.restrict a) = E.restrict (i a) := rfl

theorem coneMap_eval (x : D.H) :
    h.coneMap D E he (D.eval x) = E.eval (mapH D E i he x) := by
  obtain ⟨z,rfl⟩ := D.cls_surjective x
  rfl

theorem cone [IsReduced (L ⊗[K] D.Cone)] :
    Extends K L (h.coneMap D E he) := h.reduction (h.equations D E he)

end Extends
end
end CharTwo.Scalar
