import CharTwo.BarNerveCohomology

/-! Natural comparison for morphisms of augmented algebras. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}

variable {B : Type} [Ring B] [Algebra K B] {η : B →ₐ[K] K}
  (F : A →ₐ[K] B) (hF : ∀ x, η (F x) = ε x)

def pull : Cochain K B →ₐ[K] Cochain K A := cochainMap F.toNonUnitalAlgHom

@[simp] theorem pull_apply (f : Cochain K B) (l : List A) : pull F f l = f (l.map F) := rfl

theorem pull_mem {n : ℕ} {f : Cochain K B} (h : f ∈ piece K B n) :
    pull F f ∈ piece K A n := cochainMap_mem _ h

theorem shift_pull (f : Cochain K B) (x : A) :
    shift x (pull F f) = pull F (shift (F x) f) := rfl

theorem pull_d (f : Cochain K B) : pull F (d K B f) = d K A (pull F f) :=
  (d_cochainMap _ f).symm

theorem pull_id (f : Cochain K A) : pull (AlgHom.id K A) f = f := by
  ext l
  change f (l.map id) = f l
  rw [List.map_id]

theorem pull_comp {D : Type} [Ring D] [Algebra K D] (T : B →ₐ[K] D) (f : Cochain K D) :
    pull (T.comp F) f = pull F (pull T f) := by
  ext l
  rw [pull_apply, pull_apply, pull_apply, List.map_map]
  rfl

include hF

theorem pull_edge : pull F (edge η) = edge ε := by
  ext l
  obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := l
  · rfl
  · exact hF x
  · rfl

theorem pull_delta (f : Cochain K B) : pull F (delta η f) = delta ε (pull F f) := by
  rw [delta_apply, map_add, map_add, pull_d, map_mul, map_mul, pull_edge F hF, delta_apply]

theorem reduced_map (x : A) : reduced η (F x) = augmentationMap F hF (reduced ε x) := by
  apply Subtype.ext
  rw [augmentationMap_apply, Resolution.reduced_val, Resolution.reduced_val, map_sub,
    AlgHom.commutes, hF]

theorem pull_inc (f : Cochain K (V η)) :
    pull F (inc η f) = inc ε (cochainMap (augmentationMap F hF) f) := by
  ext l
  rw [pull_apply, inc_apply, inc_apply, cochainMap_apply, List.map_map, List.map_map]
  exact congrArg f.val (List.map_congr_left fun x _ => reduced_map F hF x)

theorem res_pull (f : Cochain K B) :
    res ε (pull F f) = cochainMap (augmentationMap F hF) (res η f) := by
  ext l
  rw [res_apply, pull_apply, cochainMap_apply, res_apply, List.map_map, List.map_map]
  rfl

theorem pull_hom (f : Cochain K B) : pull F (hom η f) = hom ε (pull F f) := by
  ext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [← shift_apply x, shift_pull, shift_hom, map_add, map_smul, hF, reduced_map F hF,
      augmentationMap_apply, Cochain.add_apply, ih, ← shift_apply x (hom ε _), shift_hom,
      shift_pull, shift_pull, shift_pull, map_one, Cochain.add_apply]

variable {C D : Type} [Ring C] [Algebra K C] [Ring D] [Algebra K D]
  (e : Cochain K A ≃ₐ[K] C) (e' : Cochain K B ≃ₐ[K] D)
  [CharP K 2]

/-- Pullback on the full complex. -/
def pullCycles : cycles η e' →ₐ[K] cycles ε e :=
  (((e.toAlgHom.comp (pull F)).comp e'.symm.toAlgHom).comp (cycles η e').val).codRestrict
    (cycles ε e) (fun z => by
      change differential ε e (e (pull F (e'.symm z.val))) = 0
      rw [differential_e, ← pull_delta F hF, delta_cycle, map_zero, map_zero])

@[simp] theorem pullCycles_val (z : cycles η e') :
    (pullCycles F hF e e' z).val = e (pull F (e'.symm z.val)) := rfl

def pullH : Cohom η e' →ₐ[K] Cohom ε e :=
  Ideal.Quotient.liftₐ (boundaries η e') ((cls ε e).comp (pullCycles F hF e e')) <| by
    rintro z ⟨f, hf⟩
    change cls ε e (pullCycles F hF e e' z) = 0
    apply (cls_zero ε e).mpr
    refine ⟨e (pull F (e'.symm f)), ?_⟩
    rw [differential_e, ← pull_delta F hF, pullCycles_val, ← hf, differential_apply,
      AlgEquiv.symm_apply_apply]

@[simp] theorem pullH_cls (z : cycles η e') :
    pullH F hF e e' (cls η e' z) = cls ε e (pullCycles F hF e e' z) := rfl

theorem comparison_natural (x : Cohom η e') :
    comparison ε e (pullH F hF e e' x) = augmentedMap F hF (comparison η e' x) := by
  obtain ⟨z, rfl⟩ := cls_surjective η e' x
  rw [pullH_cls, comparison_cls, comparison_cls, augmentedMap, map_cls]
  apply congrArg (Bar.cls K (V ε))
  apply Subtype.ext
  rw [restrict_val, pullCycles_val, AlgEquiv.symm_apply_apply, res_pull F hF]
  rfl

theorem pullH_degree {n : ℕ} {x : Cohom η e'} (h : x ∈ degree η e' n) :
    pullH F hF e e' x ∈ degree ε e n := by
  rw [← comparison_degree, comparison_natural]
  exact map_mem_degree _ ((comparison_degree η e').mpr h)


end
end CharTwo.Bar.Nerve
