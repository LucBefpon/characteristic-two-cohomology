import CharTwo.BarNerveNormalize

/-!
# Full bar cohomology as a quotient of cycles
We work in any algebraic coordinates for the full cochains. In particular
the algebra of regular cochains on all powers can be used directly.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

variable {C : Type} [Ring C] [Algebra K C] (e : Cochain K A ≃ₐ[K] C)

/-- Differential expressed in the chosen coordinates. -/
def differential : Module.End K C :=
  e.toLinearMap.comp ((delta ε).comp e.symm.toLinearMap)

theorem differential_apply (z : C) :
    differential ε e z = e (delta ε (e.symm z)) := rfl

@[simp] theorem differential_e (f : Cochain K A) :
    differential ε e (e f) = e (delta ε f) := by
  rw [differential_apply, AlgEquiv.symm_apply_apply]

variable [CharP K 2]

@[simp] theorem differential_sq (f : C) : differential ε e (differential ε e f) = 0 := by
  rw [differential_apply ε e f, differential_e, delta_sq, map_zero]

theorem differential_mul (f g : C) :
    differential ε e (f*g) = differential ε e f * g + f * differential ε e g := by
  simp [differential_apply, delta_mul]

def cycles : Subalgebra K C where
  carrier := {z | differential ε e z = 0}
  zero_mem' := map_zero _
  one_mem' := by simp [differential_apply]
  add_mem' := by
    intro f g hf hg
    change differential ε e (f + g) = 0
    rw [map_add, show differential ε e f = 0 from hf,
      show differential ε e g = 0 from hg, zero_add]
  mul_mem' := by
    intro f g hf hg
    change differential ε e (f*g) = 0
    rw [differential_mul, show differential ε e f = 0 from hf,
      show differential ε e g = 0 from hg, zero_mul, mul_zero, zero_add]
  algebraMap_mem' := by
    intro c
    change differential ε e (algebraMap K C c) = 0
    simp [differential_apply]

@[simp] theorem d_cycle (z : cycles ε e) : differential ε e z.val = 0 := z.prop

theorem delta_cycle (z : cycles ε e) : delta ε (e.symm z.val) = 0 :=
  e.injective ((d_cycle ε e z).trans (map_zero e).symm)

def boundaries : Ideal (cycles ε e) where
  carrier := {z | ∃ f, differential ε e f = z.val}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro x y ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, (map_add _ _ _).trans (congrArg₂ (· + ·) hf hg)⟩
  smul_mem' := by
    rintro z x ⟨f, hf⟩
    refine ⟨z.val * f, ?_⟩
    rw [differential_mul, d_cycle, zero_mul, zero_add, hf]
    rfl

instance boundaries_twoSided : (boundaries ε e).IsTwoSided where
  mul_mem_of_left := by
    rintro x z ⟨f, hf⟩
    refine ⟨f * z.val, ?_⟩
    rw [differential_mul, d_cycle, mul_zero, add_zero, hf]
    rfl

abbrev Cohom := ↥(cycles ε e) ⧸ boundaries ε e

def cls : cycles ε e →ₐ[K] Cohom ε e := Ideal.Quotient.mkₐ K (boundaries ε e)

theorem cls_surjective : Function.Surjective (cls ε e) :=
  Ideal.Quotient.mkₐ_surjective K (boundaries ε e)

theorem cls_eq {z w : cycles ε e} : cls ε e z = cls ε e w ↔
    ∃ f, differential ε e f = z.val - w.val := Ideal.Quotient.eq

theorem cls_zero {z : cycles ε e} : cls ε e z = 0 ↔
    ∃ f, differential ε e f = z.val := Ideal.Quotient.eq_zero_iff_mem

/-- Extend a normalized cycle to a full cycle. -/
def extend : Bar.cycles K (V ε) →ₐ[K] cycles ε e :=
  ((e.toAlgHom.comp (inc ε)).comp (Bar.cycles K (V ε)).val).codRestrict (cycles ε e)
    (fun z => by
      change differential ε e (e (inc ε z.val)) = 0
      rw [differential_e, ← inc_d, Bar.d_cycle, map_zero, map_zero])

/-- Restrict a full cycle to the augmentation ideal. -/
def restrict : cycles ε e →ₐ[K] Bar.cycles K (V ε) :=
  (((res ε).comp e.symm.toAlgHom).comp (cycles ε e).val).codRestrict (Bar.cycles K (V ε))
    (fun z => by
      change d K (V ε) (res ε (e.symm z.val)) = 0
      rw [← res_delta, delta_cycle, map_zero])

@[simp] theorem extend_val (z : Bar.cycles K (V ε)) :
    (extend ε e z).val = e (inc ε z.val) := rfl

@[simp] theorem restrict_val (z : cycles ε e) :
    (restrict ε e z).val = res ε (e.symm z.val) := rfl

def toBar : Cohom ε e →ₐ[K] Bar.H K (V ε) :=
  Ideal.Quotient.liftₐ (boundaries ε e) ((Bar.cls K (V ε)).comp (restrict ε e)) <| by
    rintro z ⟨f, hf⟩
    change Bar.cls K (V ε) (restrict ε e z) = 0
    apply Bar.cls_eq_zero_iff.mpr
    exact ⟨res ε (e.symm f), by
      rw [← res_delta, restrict_val, ← hf, differential_apply, AlgEquiv.symm_apply_apply]⟩

def fromBar : Bar.H K (V ε) →ₐ[K] Cohom ε e :=
  Ideal.Quotient.liftₐ (Bar.boundaries K (V ε)) ((cls ε e).comp (extend ε e)) <| by
    rintro z ⟨f, hf⟩
    change cls ε e (extend ε e z) = 0
    apply (cls_zero ε e).mpr
    exact ⟨e (inc ε f), by rw [differential_e, ← inc_d, hf, extend_val]⟩

@[simp] theorem toBar_cls (z : cycles ε e) :
    toBar ε e (cls ε e z) = Bar.cls K (V ε) (restrict ε e z) := rfl

@[simp] theorem fromBar_cls (z : Bar.cycles K (V ε)) :
    fromBar ε e (Bar.cls K (V ε) z) = cls ε e (extend ε e z) := rfl

/-- Multiplicative identification of the full cycle quotient with normalized bar cohomology. -/
def comparison : Cohom ε e ≃ₐ[K] Bar.H K (V ε) :=
  AlgEquiv.ofAlgHom (toBar ε e) (fromBar ε e)
    (by
      ext x
      obtain ⟨z, rfl⟩ := Bar.cls_surjective K (V ε) x
      rw [AlgHom.comp_apply, fromBar_cls, toBar_cls, AlgHom.id_apply]
      apply congrArg (Bar.cls K (V ε))
      exact Subtype.ext (by rw [restrict_val, extend_val, AlgEquiv.symm_apply_apply, res_inc]))
    (by
      ext x
      obtain ⟨z, rfl⟩ := cls_surjective ε e x
      rw [AlgHom.comp_apply, toBar_cls, fromBar_cls, AlgHom.id_apply]
      symm
      apply (cls_eq ε e).mpr
      refine ⟨e (hom ε (e.symm z.val)), ?_⟩
      rw [differential_e, ← normalization_cycle ε (delta_cycle ε e z), map_sub,
        AlgEquiv.apply_symm_apply, extend_val, restrict_val])

@[simp] theorem comparison_cls (z : cycles ε e) :
    comparison ε e (cls ε e z) = Bar.cls K (V ε) (restrict ε e z) := rfl

@[simp] theorem comparison_symm_cls (z : Bar.cycles K (V ε)) :
    (comparison ε e).symm (Bar.cls K (V ε) z) = cls ε e (extend ε e z) := rfl

def degree (n : ℕ) : Submodule K (Cohom ε e) :=
  ((piece K A n).comap (e.symm.toLinearMap.comp (cycles ε e).val.toLinearMap)).map
    (cls ε e).toLinearMap

theorem mem_degree {n : ℕ} {x : Cohom ε e} : x ∈ degree ε e n ↔
    ∃ z : cycles ε e, e.symm z.val ∈ piece K A n ∧ cls ε e z = x := Iff.rfl

theorem comparison_degree {n : ℕ} {x : Cohom ε e} :
    comparison ε e x ∈ Bar.degree K (V ε) n ↔ x ∈ degree ε e n := by
  constructor
  · intro h
    obtain ⟨z,hz,hx⟩ := Bar.mem_degree.mp h
    refine (mem_degree ε e).mpr ⟨extend ε e z, ?_, ?_⟩
    · rw [extend_val, AlgEquiv.symm_apply_apply]
      exact inc_mem ε hz
    · rw [← comparison_symm_cls, hx, AlgEquiv.symm_apply_apply]
  · intro h
    obtain ⟨z,hz,rfl⟩ := (mem_degree ε e).mp h
    exact Bar.mem_degree.mpr ⟨restrict ε e z, res_mem ε hz, rfl⟩


end
end CharTwo.Bar.Nerve
