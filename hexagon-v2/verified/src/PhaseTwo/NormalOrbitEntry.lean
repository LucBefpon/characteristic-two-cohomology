import PhaseTwo.NormalOrbitRational

/-! # Matrix coordinates for one orbit of ordinary induced sections -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

open HeightField
variable {T : H.Representation (a.space u)}
    (hT : T.TestMap a.pair.layer (a.space u).subtype)

abbrev Fibre := {l : ↥s.support // g.index l = u}

def put (i : g.Fibre u) :
    induced d i.val.val.val →ₗ[E] E ⊗[K] a.space u :=
  (g.extension u).symm.toLinearMap.comp
    (LinearMap.single E (fun j : g.Fibre u => ↥(induced d j.val.val.val)) i)

theorem component_put (i : g.Fibre u) (x : induced d i.val.val.val) :
    g.component u i (g.put u i x) = x := by
  change g.extension u ((g.extension u).symm (Pi.single i x)) i = _
  rw [LinearEquiv.apply_symm_apply,Pi.single_eq_same]

theorem component_miss {i l : g.Fibre u} (h : i ≠ l) (x : induced d l.val.val.val) :
    g.component u i (g.put u l x) = 0 := by
  change g.extension u ((g.extension u).symm (Pi.single l x)) i = _
  rw [LinearEquiv.apply_symm_apply,Pi.single_eq_of_ne h]

theorem components_ext {x y : E ⊗[K] a.space u}
    (h : ∀ i, g.component u i x = g.component u i y) : x = y :=
  (g.extension u).injective (funext h)

theorem components_sum (x : E ⊗[K] a.space u) :
    (∑ i : g.Fibre u, g.put u i (g.component u i x)) = x := by
  apply g.components_ext
  intro i
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),g.component_put]
  exact fun l _ hl => g.component_miss u (Ne.symm hl) _

include hT in
theorem component_action (θ : H.Dual) (i : g.Fibre u) (x : E ⊗[K] a.space u) :
    g.component u i ((T.action θ).baseChange E x) =
      (s.cells.act i.val).action (j.inv.dual (upperDual E θ)) (g.component u i x) := by
  obtain ⟨U,_,hu,hc⟩ := g.extension_test u hT
  rw [← hu]
  exact ((Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr (hc i)) _ x).symm

include hT in
theorem put_action (θ : H.Dual) (i : g.Fibre u) (x : induced d i.val.val.val) :
    (T.action θ).baseChange E (g.put u i x) =
      g.put u i ((s.cells.act i.val).action (j.inv.dual (upperDual E θ)) x) := by
  apply g.components_ext
  intro l
  rw [g.component_action u hT]
  by_cases h : l = i
  · subst l
    rw [g.component_put,g.component_put]
  rw [g.component_miss u h,g.component_miss u h,map_zero]

end Grouped
end PhaseTwo.NormalOrbit
