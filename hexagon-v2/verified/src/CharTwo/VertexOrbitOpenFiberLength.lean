import CharTwo.VertexOrbitOpenFiberRing
import CharTwo.DegreeBasic
import Mathlib.RingTheory.Nakayama

/-!
# The length of a special fibre dominates the generic degree

Lift a basis of the fibre. Nakayama gives a scalar equal to one at
the specified point which multiplies the whole finite module into
their span. Injectivity of multiplication gives the rank inequality.
There is no flatness or regularity assumption on the point.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable (i : B →ₐ[K] A) (y : B →ₐ[K] K) (hf : i.toRingHom.Finite)

def fiberLinear :
    letI := i.toAlgebra
    A →ₛₗ[y.toRingHom] fiberRing i y :=
  letI := i.toAlgebra
  { (fiberQuot i y).toAddMonoidHom with
    map_smul' := fun b a => by
      change fiberQuot i y (i b * a) = y b • fiberQuot i y a
      rw [map_mul,fiberQuot_apply,Algebra.smul_def] }

include hf in
theorem fiber_finite : Module.Finite K (fiberRing i y) := by
  let := i.toAlgebra
  let : Module.Finite B A := hf
  exact Module.Finite.of_surjective (fiberLinear i y) (fiberQuot_surjective i y)

theorem fiber_span {ι : Type} (x : ι → A)
    (hx : Submodule.span K (Set.range (fun j => fiberQuot i y (x j))) = ⊤) :
    letI := i.toAlgebra
    (⊤ : Submodule B A) ≤ Submodule.span B (Set.range x) ⊔
      (RingHom.ker y.toRingHom) • (⊤ : Submodule B A) := by
  let := i.toAlgebra
  let N := Submodule.span B (Set.range x)
  have lift (z : fiberRing i y) : ∃ a ∈ N, fiberQuot i y a = z := by
    have hz : z ∈ Submodule.span K (Set.range (fun j => fiberQuot i y (x j))) :=
      hx.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨j,rfl⟩ := h
      exact ⟨x j,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
    | zero => exact ⟨0,N.zero_mem,map_zero _⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨a,ha,rfl⟩ := h₁
      obtain ⟨b,hb,rfl⟩ := h₂
      exact ⟨a+b,N.add_mem ha hb,map_add _ _ _⟩
    | smul c _ _ h =>
      obtain ⟨a,ha,rfl⟩ := h
      refine ⟨algebraMap K B c • a,N.smul_mem _ ha,?_⟩
      change fiberQuot i y (i (algebraMap K B c) * a) = _
      rw [i.commutes,←Algebra.smul_def,map_smul]
  intro a _
  obtain ⟨b,hb,he⟩ := lift (fiberQuot i y a)
  rw [Ideal.smul_top_eq_map]
  refine Submodule.mem_sup.mpr ⟨b,hb,a-b,?_,add_sub_cancel _ _⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show fiberQuot i y (a-b) = 0 by
    rw [map_sub,he,sub_self])

include hf in
theorem degree_le_fiber [IsDomain A] [IsDomain B] (hi : Function.Injective i) :
    Degree.degree i.toRingHom hi ≤ Module.finrank K (fiberRing i y) := by
  let := i.toAlgebra
  let : Module.Finite B A := hf
  let := fiber_finite i y hf
  let I := Fin (Module.finrank K (fiberRing i y))
  let b := Module.finBasis K (fiberRing i y)
  choose x hx using fun j : I => fiberQuot_surjective i y (b j)
  let N := Submodule.span B (Set.range x)
  have he : Submodule.span K (Set.range (fun j => fiberQuot i y (x j))) = ⊤ := by
    rw [show (fun j => fiberQuot i y (x j)) = b from funext hx]
    exact b.span_eq
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl (fiber_span i y x he)
  have hn : i r ≠ 0 := by
    intro hz
    have h : y (r - 1) = 0 := hr
    rw [hi (hz.trans (map_zero _).symm),map_sub,map_zero,map_one,zero_sub,neg_eq_zero] at h
    exact one_ne_zero h
  let v : A →ₗ[B] N := (LinearMap.lsmul B A r).codRestrict N fun a =>
    hr' (Submodule.smul_mem_pointwise_smul a r ⊤ Submodule.mem_top)
  have hv : Function.Injective v := fun _ _ h => mul_left_cancel₀ hn (congrArg Subtype.val h)
  let : Module.Finite B N := Module.Finite.span_of_finite B (Set.finite_range x)
  have hc : Module.finrank B N ≤ Fintype.card I := finrank_range_le_card x
  rw [Degree.degree_eq_rank]
  exact (LinearMap.finrank_le_finrank_of_injective hv).trans
    (hc.trans (le_of_eq (Fintype.card_fin _)))

end
end CharTwo.OrbitOpen
