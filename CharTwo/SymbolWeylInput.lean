import CharTwo.SymbolOrdinaryBlock
import CharTwo.SymbolFlagComparison

/-!
# From an integral model and ordinary simple modules to the symbol comparison

The characteristic-zero input is indexed by all ordinary dominant
characters, including those not fixed by opposition. Only the ordinary
dimension comparison and the generic simple modules remain in this
algebraic step. The Peter–Weyl projection and its compatibility with
inversion are obtained in the special fiber by the finite-stage rank
argument.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol Symbol.Integral CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra ℚ B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {H : AffineGroup ℚ B} {S : H.Torus F.rank}

/-- The ordinary Weyl dimension identity for one generic simple
module and the actual induced module on the special fiber. -/
structure WeylModule (d : F.Data) (S : H.Torus F.rank) (i : F.P) where
  M : Type
  [add : AddCommGroup M]
  [module : Module ℚ M]
  [finite : Module.Finite ℚ M]
  V : H.Representation M
  highest : HighestSimple S d.properHeight i V
  dimension : Module.finrank ℚ M = d.inducedRank i

attribute [instance] WeylModule.add WeylModule.module WeylModule.finite

structure WeylInput (d : F.Data) (S : H.Torus F.rank) where
  separates : Function.Injective H.regular
  y : H.Point ℚ
  acts : ∀ t, ∃ u, S.τ t * y = y * S.τ u ∧ ∀ j, character j u = character (d.w₀ j) t
  simple : ∀ i, d.Dominant i → d.WeylModule S i

namespace WeylInput
variable (p : d.WeylInput S) (w : d.Representative) (h : d.Opposes) (e : d.Expansion)

def reversal : HeightReversal S d.properHeight where
  y := p.y
  w := d.w₀
  acts := p.acts
  height i := by
    have he := e.proper_star (h.reverses w) (-i)
    rwa [map_neg,neg_neg] at he

include p in
theorem induced_ne {i : F.P} (hi : d.Dominant i) :
    G.Induced d.weights i ≠ ⊥ := by
  let V := p.simple i hi
  have hp : 0 < Module.finrank ℚ V.M :=
    Module.finrank_pos_iff.mpr ⟨V.highest.top,0,V.highest.nonzero⟩
  rw [V.dimension,inducedRank] at hp
  intro he
  rw [he,finrank_bot] at hp
  exact (lt_irrefl _ hp)

def part (m : ℕ) (i : d.ordinaryBlock m) : d.WeylModule S i.val :=
  p.simple i.val (d.mem_ordinaryBlock.mp i.property).1

include p w h e in
theorem coefficient_bound (m : ℕ) :
    ∃ U : Submodule ℚ B, Module.Finite ℚ U ∧
      U ≤ (IntegralHopf.biSplit S d.properHeight).level (heightCut m) ∧
      ∑ n ∈ Finset.range m, d.ordinarySize n ≤ Module.finrank ℚ U := by
  have hm (i : d.ordinaryBlock m) :
      d.properHeight i.val + d.properHeight i.val ≤ heightCut m := by
    have := (d.mem_ordinaryBlock.mp i.property).2
    unfold heightCut
    omega
  obtain ⟨U,fu,hu,hr⟩ := HighestSimple.coefficient_space
    (N := fun i : d.ordinaryBlock m => (p.part m i).M) (label := fun i => i.val)
    (rep := fun i => (p.part m i).V) (fun i => (p.part m i).highest)
    Subtype.val_injective (p.reversal w h e) p.separates hm
  refine ⟨U,fu,hu,?_⟩
  rw [hr]
  exact (ordinary_square w h e m).trans_eq (Finset.sum_congr rfl (fun i _ => by
    rw [(p.part m i).dimension]))

variable {L ι : Type} [AddCommGroup L] {D : Model K L B A ι}
  (model : IntegralHopf D S F.T) [CharP K 2] [Algebra.FiniteType K A]

/-- All ordinary stage conclusions, including the cumulative lower
bound, from the integral model and the ordinary Weyl input. -/
def ordinaryData (R : d.RootGroups) (hp : d.PositiveHeights) (hd : w.Dense) :
    d.OrdinaryData where
  parameters := R
  positive := hp
  representative := w
  dense := hd
  opposes := h
  expansion := e
  sections i := p.induced_ne (d.mem_Λ _ |>.mp i.property).2
  lower := model.lower p.separates R hp w hd h e (p.coefficient_bound w h e)

end WeylInput
end
end CharTwo.AffineGroup.Flag.Data
