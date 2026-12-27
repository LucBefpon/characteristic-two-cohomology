import ProjBridgeGeometry

/-! The chart-compatible homeomorphism identifies the given sheaf, on
every open and compatibly with restriction, with the structure sheaf on
the closed projective locus. -/
noncomputable section
namespace ProjBridge.Coordinates
open Char2Atlas TopologicalSpace
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {T : ι → Subalgebra K E} [∀ i, IsFractionRing (T i) E]
    [Nonempty ι] (p : Coordinates T) (a : P.Cover T) (h : p.Overlaps a)
    {U V : Opens Y}

def identification : Identification P.stalks p.modelRings ⊤ where
  pt x := p.homeomorph a h x.val
  emb := (p.homeomorph a h).isOpenEmbedding.comp (⊤ : Opens Y).isOpenEmbedding'
  rings x := p.toModel_stalk a x.val

def image (U : Opens Y) := (p.identification a h).image (le_top : U ≤ ⊤)

def param (U : Opens Y) : U ≃ p.image a h U :=
  (p.identification a h).param (le_top : U ≤ ⊤)

theorem param_point (x : U) : (p.param a h U x).val = p.homeomorph a h x.val := rfl

theorem image_mono (i : V ≤ U) : p.image a h V ≤ p.image a h U :=
  (p.identification a h).mono le_top i

theorem image_eq (U : Opens Y) :
    (p.image a h U : Set p.Model) = p.homeomorph a h '' (U : Set Y) := by
  apply Set.ext
  intro q
  exact ⟨fun ⟨x,hx,he⟩ => ⟨x.val,hx,he⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,trivial⟩,hx,he⟩⟩

theorem image_top : p.image a h ⊤ = ⊤ := by
  apply SetLike.ext'
  rw [p.image_eq, Opens.coe_top, Opens.coe_top, Set.image_univ,
    Set.range_eq_univ.mpr (p.homeomorph a h).surjective]

def structureEquiv (U : Opens Y) :
    P.obj U ≃ₐ[K] p.structureSheaf.obj (p.image a h U) :=
  (a.equiv U).trans ((p.identification a h).pull le_top).symm

theorem structure_value (s : P.obj U) (x : U) :
    ((p.structureEquiv a h U s : Sec p.modelRings (p.image a h U)).val (p.param a h U x)) =
      (P.toSec U s).val x := by
  let o := p.identification a h
  exact congrArg (fun t : Sec P.stalks U => t.val x)
    ((o.pull le_top).apply_symm_apply (a.equiv U s))

theorem structure_natural (i : V ≤ U) (s : P.obj U) :
    p.structureEquiv a h V (P.res i s) =
      p.structureSheaf.res (p.image_mono a h i) (p.structureEquiv a h U s) := by
  apply sec_ext
  intro x
  obtain ⟨y,rfl⟩ := (p.param a h V).surjective x
  rw [p.structure_value,P.natural]
  exact (p.structure_value a h s (Opens.inclusion i y)).symm

theorem locally_iff (f : p.image a h U → E) :
    Locally f ↔ Locally (fun x : U => f (p.param a h U x)) := by
  let o := p.identification a h
  let b : Identification (fun _ : Y => (⊤ : Subalgebra K E))
      (fun _ : p.Model => (⊤ : Subalgebra K E)) ⊤ := ⟨o.pt,o.emb,fun _ => rfl⟩
  have he := b.admitted_iff (le_top : U ≤ ⊤) f
  exact ⟨fun hl => (he.mp ⟨hl,fun _ => trivial⟩).1,
    fun hl => (he.mpr ⟨hl,fun _ => trivial⟩).1⟩

end ProjBridge.Coordinates
end
