import Char2AtlasSections

/-!
Start with an independently given sheaf of K-algebras and its maps to
the common generic field. The section rings can be arbitrary types.
Injectivity and agreement with the point-ring model are not assumptions.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

structure GivenSheaf (K E Y : Type) [Field K] [Field E] [Algebra K E] [TopologicalSpace Y] where
  obj : Opens Y → Type
  [ring : ∀ U, CommRing (obj U)]
  [alg : ∀ U, Algebra K (obj U)]
  res : ∀ {U V}, V ≤ U → (obj U →ₐ[K] obj V)
  id : ∀ U (s : obj U), res le_rfl s = s
  comp : ∀ {U V W} (i : V ≤ U) (j : W ≤ V) (s : obj U), res j (res i s) = res (j.trans i) s
  glue : ∀ {U : Opens Y} {ι : Type} (W : ι → Opens Y) (i : ∀ a, W a ≤ U),
    (∀ x : U, ∃ a, x.val ∈ W a) → ∀ s : ∀ a, obj (W a),
    (∀ a b, res (inf_le_left : W a ⊓ W b ≤ W a) (s a) = res inf_le_right (s b)) →
    ∃! t : obj U, ∀ a, res (i a) t = s a
  gen : ∀ {U : Opens Y}, (U : Set Y).Nonempty → obj U →ₐ[K] E
  compat : ∀ {U V : Opens Y} (i : V ≤ U) (h : (V : Set Y).Nonempty) (s : obj U),
    gen h (res i s) = gen (h.mono i) s

attribute [instance] GivenSheaf.ring GivenSheaf.alg

namespace GivenSheaf

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    (P : GivenSheaf K E Y) {U V : Opens Y}

theorem local_ext {ι : Type} (W : ι → Opens Y) (i : ∀ a, W a ≤ U)
    (h : ∀ x : U, ∃ a, x.val ∈ W a)
    {s t : P.obj U} (eq : ∀ a, P.res (i a) s = P.res (i a) t) : s = t := by
  have ha (a b : ι) :
      P.res (inf_le_left : W a ⊓ W b ≤ W a) (P.res (i a) s) =
        P.res inf_le_right (P.res (i b) s) := by rw [P.comp, P.comp]
  exact (P.glue W i h _ ha).unique (fun _ => rfl) (fun a => (eq a).symm)

/-- Images of germs in E. All local functions are allowed as representatives. -/
def stalks (y : Y) : Subalgebra K E where
  carrier := {z | ∃ (U : Opens Y) (h : y ∈ U) (s : P.obj U), P.gen ⟨y, h⟩ s = z}
  add_mem' := by
    rintro _ _ ⟨U, hu, s, rfl⟩ ⟨V, hv, t, rfl⟩
    refine ⟨U ⊓ V, ⟨hu, hv⟩, P.res inf_le_left s + P.res inf_le_right t, ?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·) (P.compat (inf_le_left : U ⊓ V ≤ U) ⟨y, hu, hv⟩ s)
      (P.compat (inf_le_right : U ⊓ V ≤ V) ⟨y, hu, hv⟩ t)
  mul_mem' := by
    rintro _ _ ⟨U, hu, s, rfl⟩ ⟨V, hv, t, rfl⟩
    refine ⟨U ⊓ V, ⟨hu, hv⟩, P.res inf_le_left s * P.res inf_le_right t, ?_⟩
    rw [map_mul]
    exact congrArg₂ (· * ·) (P.compat (inf_le_left : U ⊓ V ≤ U) ⟨y, hu, hv⟩ s)
      (P.compat (inf_le_right : U ⊓ V ≤ V) ⟨y, hu, hv⟩ t)
  algebraMap_mem' k := ⟨⊤, trivial, algebraMap K _ k, (P.gen ⟨y, trivial⟩).commutes k⟩

def toSec (U : Opens Y) : P.obj U →ₐ[K] Sec P.stalks U where
  toFun s := ⟨fun x => P.gen ⟨x.val, x.property⟩ s,
    fun x => ⟨U, x.property, le_rfl, fun _ _ => rfl⟩,
    fun x => ⟨U, x.property, s, rfl⟩⟩
  map_zero' := sec_ext fun _ => map_zero _
  map_one' := sec_ext fun _ => map_one _
  map_add' _ _ := sec_ext fun _ => map_add _ _ _
  map_mul' _ _ := sec_ext fun _ => map_mul _ _ _
  commutes' k := sec_ext fun _ => (P.gen _).commutes k

theorem toSec_apply (s : P.obj U) (x : U) :
    (P.toSec U s).val x = P.gen ⟨x.val, x.property⟩ s := rfl

theorem natural (i : V ≤ U) (s : P.obj U) :
    P.toSec V (P.res i s) = restrict i (P.toSec U s) :=
  sec_ext fun x => P.compat i ⟨x.val, x.property⟩ s

theorem lifts (s : Sec P.stalks U) (x : U) :
    ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ U) (t : P.obj W),
      P.toSec W t = restrict i s := by
  obtain ⟨V, hv, t, ht⟩ := sec_mem s x
  obtain ⟨B, hb, ib, he⟩ := sec_locally s x
  refine ⟨V ⊓ B, ⟨hv, hb⟩, inf_le_right.trans ib, P.res inf_le_left t, ?_⟩
  apply sec_ext
  intro y
  exact (P.compat (inf_le_left : V ⊓ B ≤ V) ⟨y.val, y.property⟩ t).trans
    (ht.trans (he (Opens.inclusion (inf_le_right.trans ib) y) y.property.2).symm)

theorem surj (inj : ∀ W, Function.Injective (P.toSec W)) :
    Function.Surjective (P.toSec U) := by
  intro s
  choose W hw i t ht using P.lifts s
  have cover : ∀ x : U, ∃ a, x.val ∈ W a := fun x => ⟨x, hw x⟩
  have ha (a b : U) :
      P.res (inf_le_left : W a ⊓ W b ≤ W a) (t a) = P.res inf_le_right (t b) := by
    apply inj
    rw [P.natural, P.natural, ht, ht, restrict_comp, restrict_comp]
  obtain ⟨u, hu, _⟩ := P.glue W i cover t ha
  refine ⟨u, sec_local_ext W i cover (fun a => ?_)⟩
  rw [← P.natural, hu, ht]

end GivenSheaf
end
end Char2Atlas
