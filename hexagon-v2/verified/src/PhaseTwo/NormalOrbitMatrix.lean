import PhaseTwo.NormalOrbitEntry

/-! # The split Schur calculation for the actual K-factors -/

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

variable (v : a.I) {T' : H.Representation (a.space v)}
    (hT' : T'.TestMap a.pair.layer (a.space v).subtype)
    {f : a.space u →ₗ[K] a.space v} (hf : T.Intertwines T' f)

def matrix (f : a.space u →ₗ[K] a.space v) (i : g.Fibre u) (l : g.Fibre v) :
    induced d i.val.val.val →ₗ[E] induced d l.val.val.val :=
  (g.component v l).comp ((f.baseChange E).comp (g.put u i))

include hT hT' hf in
theorem matrix_test (i : g.Fibre u) (l : g.Fibre v) :
    (s.cells.act i.val).Intertwines (s.cells.act l.val) (g.matrix u v f i l) := by
  intro x
  apply lifted_separate j
  intro θ
  rw [Bar.FiniteGroup.slice_map]
  let α := j.inv.dual (upperDual E θ)
  change (s.cells.act l.val).action α (g.component v l (f.baseChange E (g.put u i x))) =
    g.component v l (f.baseChange E (g.put u i ((s.cells.act i.val).action α x)))
  have hh : (T'.action θ).comp f = f.comp (T.action θ) :=
    LinearMap.ext ((Bar.FiniteGroup.intertwines_all _ _ _).mp hf θ)
  rw [← g.component_action v hT' θ,← g.put_action u hT θ]
  apply congrArg (g.component v l)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hh,LinearMap.baseChange_comp,LinearMap.comp_apply]

include hT hT' hf in
theorem matrix_zero (i : g.Fibre u) (l : g.Fibre v) (h : i.val ≠ l.val) :
    g.matrix u v f i l = 0 :=
  s.cells.orth _ _ h _ (g.matrix_test u hT v hT' hf i l)

theorem on_entries (f : a.space u →ₗ[K] a.space v) (l : g.Fibre v) (x : E ⊗[K] a.space u) :
    g.component v l (f.baseChange E x) =
      ∑ i : g.Fibre u, g.matrix u v f i l (g.component u i x) := by
  conv_lhs => rw [← g.components_sum u x,map_sum,map_sum]
  rfl

include g hT hT' hf in
theorem orth (h : u ≠ v) : f = 0 := by
  apply GaloisProjection.base_injective E
  apply LinearMap.ext
  intro x
  apply g.components_ext
  intro l
  rw [LinearMap.baseChange_zero,LinearMap.zero_apply,map_zero,g.on_entries]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn : i.val ≠ l.val := fun e => h (i.property.symm.trans
    ((congrArg g.index e).trans l.property))
  rw [g.matrix_zero u hT v hT' hf i l hn,LinearMap.zero_apply]

def Acts (f : Module.End K (a.space u)) (i : g.Fibre u) (c : E) : Prop :=
  ∀ x, g.component u i (f.baseChange E x) = c • g.component u i x

include hT in
theorem acts {f : Module.End K (a.space u)} (hf : T.Intertwines T f) (i : g.Fibre u) :
    ∃ c : E, g.Acts u f i c := by
  obtain ⟨c,hc⟩ := s.cells.scalar i.val _ (g.matrix_test u hT u hT hf i i)
  refine ⟨c,fun x => ?_⟩
  rw [g.on_entries,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hc,
    LinearMap.smul_apply,LinearMap.id_apply]
  intro l _ hl
  rw [g.matrix_zero u hT u hT hf l i (fun e => hl (Subtype.ext e)),LinearMap.zero_apply]

end Grouped
end PhaseTwo.NormalOrbit
