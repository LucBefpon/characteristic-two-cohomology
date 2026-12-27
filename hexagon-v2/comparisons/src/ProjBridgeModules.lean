import Char2AtlasGivenSheaf

/-!
Module sheaves on the structure sheaf supplied to the quotient theorem.
Local freeness of rank one requires a basis on every subopen of a
neighbourhood. There is no assumption on global generators or a choice
of embedding in the function field.
-/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]

structure ModSheaf (P : GivenSheaf K E Y) where
  obj : Opens Y → Type
  [add : ∀ U, AddCommGroup (obj U)]
  [mod : ∀ U, Module (P.obj U) (obj U)]
  res : ∀ {U V : Opens Y}, V ≤ U → obj U →+ obj V
  id : ∀ {U : Opens Y} (s : obj U), res le_rfl s = s
  comp : ∀ {U V W : Opens Y} (i : V ≤ U) (j : W ≤ V) (s : obj U),
    res j (res i s) = res (j.trans i) s
  scale : ∀ {U V : Opens Y} (i : V ≤ U) (f : P.obj U) (s : obj U),
    res i (f • s) = P.res i f • res i s
  glue : ∀ {U : Opens Y} {ι : Type} (W : ι → Opens Y) (i : ∀ a, W a ≤ U),
    (∀ x : U, ∃ a, x.val ∈ W a) → ∀ s : ∀ a, obj (W a),
    (∀ a b, res (inf_le_left : W a ⊓ W b ≤ W a) (s a) = res inf_le_right (s b)) →
    ∃! t : obj U, ∀ a, res (i a) t = s a

attribute [instance] ModSheaf.add ModSheaf.mod

variable {P : GivenSheaf K E Y} {U V W : Opens Y}

namespace ModSheaf

def regular (P : GivenSheaf K E Y) : ModSheaf P where
  obj := P.obj
  res i := (P.res i).toAddMonoidHom
  id := P.id _
  comp := P.comp
  scale i := map_mul (P.res i)
  glue := P.glue

variable {L M N : ModSheaf P} {t : L.obj U}

/-- A section freely generating the sheaf on U. -/
def Frame (t : L.obj U) : Prop :=
  ∀ {V : Opens Y} (i : V ≤ U), Function.Bijective (fun a : P.obj V => a • L.res i t)

def Invertible (L : ModSheaf P) : Prop :=
  ∀ y, ∃ (U : Opens Y) (_ : y ∈ U) (t : L.obj U), Frame t

theorem Frame.res (h : Frame t) (i : V ≤ U) : Frame (L.res i t) := by
  intro W j
  simp only [L.comp]
  exact h (j.trans i)

def Frame.trivial (h : Frame t) (i : V ≤ U) : P.obj V ≃ₗ[P.obj V] L.obj V :=
  LinearEquiv.ofBijective (LinearMap.id.smulRight (L.res i t)) (h i)

theorem Frame.trivial_apply (h : Frame t) (i : V ≤ U) (f : P.obj V) :
    h.trivial i f = f • L.res i t := rfl

theorem Frame.natural (h : Frame t) (i : V ≤ U) (j : W ≤ V) (s : L.obj V) :
    (h.trivial (j.trans i)).symm (L.res j s) = P.res j ((h.trivial i).symm s) := by
  apply (h.trivial (j.trans i)).injective
  rw [LinearEquiv.apply_symm_apply, trivial_apply, ← L.comp i j, ← L.scale]
  exact congrArg (L.res j) ((h.trivial i).apply_symm_apply s).symm

theorem Frame.expansion (h : Frame t) (i : V ≤ U) (s : L.obj V) :
    (h.trivial i).symm s • L.res i t = s := (h.trivial i).apply_symm_apply s

theorem local_ext {ι : Type} (W : ι → Opens Y) (i : ∀ a, W a ≤ U)
    (cover : ∀ x : U, ∃ a, x.val ∈ W a) {s t : L.obj U}
    (eq : ∀ a, L.res (i a) s = L.res (i a) t) : s = t :=
  (L.glue W i cover (fun a => L.res (i a) t)
    (fun _ _ => by rw [L.comp, L.comp])).unique eq (fun _ => rfl)

/-- The nonvanishing locus is the locus of local generators. -/
def locus (s : L.obj ⊤) : Opens Y :=
  ⟨{y | ∃ (U : Opens Y) (_ : y ∈ U), Frame (L.res (le_top : U ≤ ⊤) s)},
   isOpen_iff_forall_mem_open.mpr (by
     rintro _ ⟨U, hu, h⟩
     exact ⟨U, fun _ hx => ⟨U, hx, h⟩, U.isOpen, hu⟩)⟩

structure Hom (L M : ModSheaf P) where
  app : ∀ U, L.obj U →ₗ[P.obj U] M.obj U
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : L.obj U),
    app V (L.res i s) = M.res i (app U s)

@[ext] theorem Hom.ext {f g : Hom L M} (h : ∀ U s, f.app U s = g.app U s) : f = g := by
  cases f
  cases g
  congr 1
  exact funext fun U => LinearMap.ext (h U)

structure Iso (L M : ModSheaf P) where
  app : ∀ U, L.obj U ≃ₗ[P.obj U] M.obj U
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : L.obj U),
    app V (L.res i s) = M.res i (app U s)

def Iso.symm (e : Iso L M) : Iso M L where
  app U := (e.app U).symm
  natural {U V} i s := by
    apply (e.app V).injective
    rw [LinearEquiv.apply_symm_apply, e.natural, LinearEquiv.apply_symm_apply]

theorem Iso.frame (e : Iso L M) (h : Frame t) : Frame (e.app U t) := by
  intro V i
  rw [← e.natural]
  simpa only [Function.comp_def, map_smul] using (e.app V).bijective.comp (h i)

structure Pairing (L M N : ModSheaf P) where
  app : ∀ U, L.obj U →ₗ[P.obj U] M.obj U →ₗ[P.obj U] N.obj U
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : L.obj U) (t : M.obj U),
    app V (L.res i s) (M.res i t) = N.res i (app U s t)

/-- Sheaf tensor product, tested against arbitrary sheaves of modules. -/
def IsTensor (p : Pairing L M N) : Prop :=
  ∀ (D : ModSheaf P) (b : Pairing L M D), ∃! h : Hom N D,
    ∀ U s t, h.app U (p.app U s t) = b.app U s t

end ModSheaf
end ProjBridge
end
