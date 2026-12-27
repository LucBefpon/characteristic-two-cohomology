import Char2AtlasSheafChart

/-! The supplied sheaf agrees naturally on every open with the concrete model. -/
namespace Char2Atlas.GivenSheaf
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {U V O : Opens Y} {P : GivenSheaf K E Y} {B : Subalgebra K E}
    {T : ι → Subalgebra K E}

namespace Patch

variable (c : P.Patch B O) (hs : Function.Surjective c.pt)

def homeo : O ≃ₜ PrimeSpectrum B :=
  (Equiv.ofBijective c.pt ⟨c.emb.injective, hs⟩).toHomeomorphOfContinuousOpen
    c.emb.continuous c.emb.isOpenMap

def affine [IsFractionRing B E] : Affine P.stalks B where
  pt p := ((c.homeo hs).symm p).val
  emb := O.isOpenEmbedding'.comp (c.homeo hs).symm.isOpenEmbedding
  localRing p z := by
    have hp : c.pt ((c.homeo hs).symm p) = p := (c.homeo hs).apply_symm_apply p
    rw [c.stalk_eq, hp, Base.mem_iff]
    rfl

end Patch

structure Cover (P : GivenSheaf K E Y) (T : ι → Subalgebra K E) where
  dom : ι → Opens Y
  patch : ∀ i, P.Patch (T i) (dom i)
  onto : ∀ i, Function.Surjective (patch i).pt
  covers : ∀ y, ∃ i, y ∈ dom i

namespace Cover
variable [∀ i, IsFractionRing (T i) E] (a : P.Cover T)

def charts (i : ι) : Affine P.stalks (T i) := (a.patch i).affine (a.onto i)

theorem cover (y : Y) : ∃ i, y ∈ (a.charts i).domain := by
  obtain ⟨i, hy⟩ := a.covers y
  let e := (a.patch i).homeo (a.onto i)
  exact ⟨i, e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩

include a in
theorem injective (U : Opens Y) : Function.Injective (P.toSec U) := by
  intro s t he
  have localEq (x : U) : ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ≤ U),
      P.res i s = P.res i t := by
    obtain ⟨j, hx⟩ := a.covers x.val
    let c := a.patch j
    obtain ⟨b, hb, i, him⟩ := Patch.basis c.emb ⟨x.val, hx⟩ x.property
    have hh : x.val ∈ overBasic c.emb b := ⟨⟨x.val, hx⟩, hb, rfl⟩
    refine ⟨_, hh, i, c.gen_injective b him ⟨x.val, hh⟩ ?_⟩
    exact (P.compat i ⟨x.val, hh⟩ s).trans
      ((congrArg (fun u : Sec P.stalks U => u.val x) he).trans
        (P.compat i ⟨x.val, hh⟩ t).symm)
  choose W hw i hi using localEq
  exact P.local_ext W i (fun x => ⟨x, hw x⟩) hi

def equiv (U : Opens Y) : P.obj U ≃ₐ[K] Sec P.stalks U :=
  AlgEquiv.ofBijective (P.toSec U) ⟨a.injective U, P.surj a.injective⟩

theorem equiv_apply (s : P.obj U) (x : U) :
    (a.equiv U s).val x = P.gen ⟨x.val, x.property⟩ s := rfl

theorem natural (i : V ≤ U) (s : P.obj U) :
    a.equiv V (P.res i s) = restrict i (a.equiv U s) := P.natural i s

theorem symm_natural (i : V ≤ U) (s : Sec P.stalks U) :
    P.res i ((a.equiv U).symm s) = (a.equiv V).symm (restrict i s) := by
  apply (a.equiv V).injective
  rw [a.natural, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/- Injectivity into E follows on every nonempty open, without
irreducibility or injectivity assumptions on the supplied sheaf. -/
include a in
theorem gen_injective (h : (U : Set Y).Nonempty) : Function.Injective (P.gen h) :=
  fun _ _ he => (a.equiv U).injective (sec_ext fun _ => he)

end Cover
end
end Char2Atlas.GivenSheaf
