import Char2AtlasReducedGerms
import Char2AtlasBaseOpen

/-!
Morphisms of the concrete locally ringed spaces. The input maps are on
sections. The condition on units states locality on germs, without assuming
a map on stalks, or any action on points.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Q Y Z : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [TopologicalSpace Y] [TopologicalSpace Z] {L : Y → Subalgebra K E}
    {M : Z → Subalgebra K Q} {U V : Opens Y}

def preimage {f : Z → Y} (hf : Continuous f) (U : Opens Y) : Opens Z :=
  ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf⟩

theorem preimage_le {f : Z → Y} (hf : Continuous f) (i : V ≤ U) :
    preimage hf V ≤ preimage hf U := Set.preimage_mono i

structure RingedMap (L : Y → Subalgebra K E) (M : Z → Subalgebra K Q) where
  pt : Z → Y
  cont : Continuous pt
  app : ∀ U : Opens Y, Sec L U →ₐ[K] Sec M (preimage cont U)
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : Sec L U),
    restrict (preimage_le cont i) (app U s) = app V (restrict i s)
  localOnGerms : ∀ (U : Opens Y) (x : Z) (h : pt x ∈ U) (s : Sec L U),
    IsUnit (germ M ⟨x, h⟩ (app U s)) → IsUnit (germ L ⟨pt x, h⟩ s)

namespace RingedMap
variable (f : RingedMap L M)

theorem same (x : Z) (h : f.pt x ∈ U) (k : f.pt x ∈ V) (s : Sec L U) (t : Sec L V)
    (e : germ L ⟨f.pt x, h⟩ s = germ L ⟨f.pt x, k⟩ t) :
    germ M ⟨x, h⟩ (f.app U s) = germ M ⟨x, k⟩ (f.app V t) := by
  obtain ⟨W, hw, i, j, he⟩ := (germ_eq_iff s t h k).mp (congrArg Subtype.val e)
  have he' : restrict (preimage_le f.cont i) (f.app U s) =
      restrict (preimage_le f.cont j) (f.app V t) := by
    rw [f.natural i, f.natural j, he]
  exact congrArg (germ M (U := preimage f.cont W) ⟨x, hw⟩) he'

theorem stalk (rep : Representatives L) (x : Z) :
    ∃ u : L (f.pt x) →ₐ[K] M x, IsLocalHom u ∧ ∀ (U : Opens Y) (h : f.pt x ∈ U) (s : Sec L U),
      u (germ L ⟨f.pt x, h⟩ s) = germ M ⟨x, h⟩ (f.app U s) := by
  choose W hw r hr using rep (f.pt x)
  let v := fun a : L (f.pt x) => germ M ⟨x, hw a⟩ (f.app _ (r a))
  have hv (U : Opens Y) (h : f.pt x ∈ U) (s : Sec L U) :
      v (germ L ⟨f.pt x, h⟩ s) = germ M ⟨x, h⟩ (f.app U s) :=
    f.same x _ _ _ _ (hr _)
  have pair (a b : L (f.pt x)) :
      ∃ (V : Opens Y) (h : f.pt x ∈ V) (s t : Sec L V),
        germ L ⟨f.pt x, h⟩ s = a ∧ germ L ⟨f.pt x, h⟩ t = b :=
    ⟨W a ⊓ W b, ⟨hw a, hw b⟩, restrict inf_le_left (r a), restrict inf_le_right (r b), hr a, hr b⟩
  let u : L (f.pt x) →ₐ[K] M x := {
    toFun := v
    map_zero' := (hv ⊤ trivial 0).trans (by rw [map_zero (f.app ⊤)]; rfl)
    map_one' := (hv ⊤ trivial 1).trans (by rw [map_one (f.app ⊤)]; rfl)
    map_mul' := by
      intro a b
      obtain ⟨V, h, s, t, rfl, rfl⟩ := pair a b
      rw [← map_mul, hv, map_mul, map_mul, hv, hv]
    map_add' := by
      intro a b
      obtain ⟨V, h, s, t, rfl, rfl⟩ := pair a b
      rw [← map_add, hv, map_add, map_add, hv, hv]
    commutes' k := (hv ⊤ trivial (algebraMap K _ k)).trans (by rw [(f.app ⊤).commutes]; rfl) }
  refine ⟨u, ⟨fun a ha => ?_⟩, hv⟩
  obtain ⟨U, h, s, rfl⟩ := rep (f.pt x) a
  apply f.localOnGerms U x h s
  rw [← hv]
  exact ha

end RingedMap
end
end Char2Atlas
