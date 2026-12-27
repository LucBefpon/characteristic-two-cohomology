import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi

/-!
Sections with values in a common field. A value at a point is a *germ* in
the field, not an evaluation in the residue field. On a domain chart a
single fraction has a constant value in this sense wherever it is defined.
The affine comparison is in Char2AtlasAffine and Char2AtlasFractions.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {Y E K : Type} [TopologicalSpace Y] {U V W : Opens Y}

/-- Around each point the function is represented by just one field element. -/
def Locally (f : U → E) : Prop :=
  ∀ x : U, ∃ V : Opens Y, x.val ∈ V ∧ V ≤ U ∧ ∀ y : U, y.val ∈ V → f y = f x

theorem locally_const (a : E) : Locally (U := U) (fun _ => a) :=
  fun x => ⟨U, x.property, le_rfl, fun _ _ => rfl⟩

theorem Locally.map {E' : Type} {f : U → E} (h : Locally f) (g : E → E') :
    Locally (fun x => g (f x)) := by
  intro x
  obtain ⟨V, hx, hv, he⟩ := h x
  exact ⟨V, hx, hv, fun y hy => congrArg g (he y hy)⟩

theorem Locally.map₂ {f g : U → E} (hf : Locally f) (hg : Locally g) (b : E → E → E) :
    Locally (fun x => b (f x) (g x)) := by
  intro x
  obtain ⟨V, hx, hv, he⟩ := hf x
  obtain ⟨W, hx', _, he'⟩ := hg x
  exact ⟨V ⊓ W, ⟨hx, hx'⟩, inf_le_left.trans hv, fun y hy =>
    congrArg₂ b (he y hy.1) (he' y hy.2)⟩

theorem Locally.restrict {f : U → E} (h : Locally f) (i : V ≤ U) :
    Locally (fun y => f (Opens.inclusion i y)) := by
  intro y
  obtain ⟨W, hy, _, he⟩ := h (Opens.inclusion i y)
  exact ⟨W ⊓ V, ⟨hy, y.property⟩, inf_le_right, fun z hz => he _ hz.1⟩

/-- Pointwise conditions can prescribe stalk membership, an ideal, or a fractional module. -/
def Admitted (B : Y → Set E) (f : U → E) : Prop :=
  Locally f ∧ ∀ x : U, f x ∈ B x.val

/-- Unique gluing over every family of opens, including an empty cover of the empty open. -/
theorem glue_values {ι : Type*} {B : Y → Set E} (W : ι → Opens Y)
    (sub : ∀ i, W i ≤ U) (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    (s : ∀ i, W i → E) (hs : ∀ i, Admitted B (s i))
    (agree : ∀ i j (x : Y) (hi : x ∈ W i) (hj : x ∈ W j), s i ⟨x, hi⟩ = s j ⟨x, hj⟩) :
    ∃! t : U → E, Admitted B t ∧ ∀ i (x : W i), t (Opens.inclusion (sub i) x) = s i x := by
  classical
  choose a ha using cover
  let t := fun x : U => s (a x) ⟨x.val, ha x⟩
  have ht (x : U) (i : ι) (h : x.val ∈ W i) : t x = s i ⟨x.val, h⟩ :=
    agree (a x) i _ (ha x) h
  refine ⟨t, ⟨⟨?_, fun x => (hs (a x)).2 ⟨x.val, ha x⟩⟩, fun i x => ht _ i x.property⟩, ?_⟩
  · intro x
    obtain ⟨V, hx, hv, he⟩ := (hs (a x)).1 ⟨x.val, ha x⟩
    exact ⟨V, hx, hv.trans (sub _), fun y hy =>
      (ht y (a x) (hv hy)).trans (he ⟨y.val, hv hy⟩ hy)⟩
  · intro u hu
    funext x
    exact hu.2 (a x) ⟨x.val, ha x⟩

variable [Field K] [Field E] [Algebra K E]
variable (L : Y → Subalgebra K E)

/-- The concrete ring of sections. No restriction or gluing law is an input. -/
def sections (U : Opens Y) : Subalgebra K (U → E) where
  carrier := {f | Admitted (fun x => (L x : Set E)) f}
  add_mem' := fun hf hg =>
    ⟨hf.1.map₂ hg.1 (· + ·), fun x => (L x.val).add_mem (hf.2 x) (hg.2 x)⟩
  mul_mem' := fun hf hg =>
    ⟨hf.1.map₂ hg.1 (· * ·), fun x => (L x.val).mul_mem (hf.2 x) (hg.2 x)⟩
  algebraMap_mem' := fun c =>
    ⟨locally_const (algebraMap K E c), fun x => (L x.val).algebraMap_mem c⟩

abbrev Sec (U : Opens Y) := ↥(sections L U)

variable {L}

theorem sec_ext {f g : Sec L U} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

theorem sec_locally (f : Sec L U) : Locally f.val := f.property.1

theorem sec_mem (f : Sec L U) (x : U) : f.val x ∈ L x.val := f.property.2 x

def restrict (i : V ≤ U) : Sec L U →ₐ[K] Sec L V where
  toFun f := ⟨fun x => f.val (Opens.inclusion i x),
    (sec_locally f).restrict i, fun x => sec_mem f (Opens.inclusion i x)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem restrict_id (f : Sec L U) : restrict le_rfl f = f := rfl

theorem restrict_comp (i : V ≤ U) (j : W ≤ V) (f : Sec L U) :
    restrict j (restrict i f) = restrict (j.trans i) f := rfl

theorem restrict_apply (i : V ≤ U) (f : Sec L U) (x : V) :
    (restrict i f).val x = f.val (Opens.inclusion i x) := rfl

/-- The sheaf equalizer condition, in the language of sections and their restrictions. -/
theorem sheaf {ι : Type*} (W : ι → Opens Y)
    (sub : ∀ i, W i ≤ U) (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    (s : ∀ i, Sec L (W i))
    (agree : ∀ i j, restrict (inf_le_left : W i ⊓ W j ≤ W i) (s i) =
      restrict inf_le_right (s j)) :
    ∃! t : Sec L U, ∀ i, restrict (sub i) t = s i := by
  obtain ⟨f, ⟨hf, he⟩, unique⟩ := glue_values (B := fun x => (L x : Set E)) W sub cover
    (fun i => (s i).val) (fun i => (s i).property)
    (fun i j x hi hj => congrArg (fun z : Sec L (W i ⊓ W j) => z.val ⟨x, hi, hj⟩) (agree i j))
  refine ⟨⟨f, hf⟩, fun i => sec_ext (he i), fun u hu => Subtype.ext (unique u.val ?_)⟩
  exact ⟨u.property, fun i x => congrArg (fun z : Sec L (W i) => z.val x) (hu i)⟩

theorem sec_local_ext {ι : Type*} (W : ι → Opens Y)
    (sub : ∀ i, W i ≤ U) (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    {f g : Sec L U} (eq : ∀ i, restrict (sub i) f = restrict (sub i) g) : f = g := by
  apply sec_ext
  intro x
  obtain ⟨i, hi⟩ := cover x
  exact congrArg (fun z : Sec L (W i) => z.val ⟨x.val, hi⟩) (eq i)

end
end Char2Atlas
