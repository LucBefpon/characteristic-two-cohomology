import CharTwo.CascadeReduction
import CharTwo.CartanFinite

/-!
# Joint theorem after the open-cell and finite generation arguments

Both formulations use the given group, torus and positive subsystem.
The first uses the ordinary rank condition in the given characteristic.
The second derives it from generic simple modules and simultaneous
reduction of the ordinary two-sided stages.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Vertex Symbol Symbol.Integral
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (red : G.Reductive) (hp : Free.RegularPairing K d.degreePart)
  (hnon : d.roots.Nonempty) (ht : F.T.SelfCentralizing) (hb : F.T.RootBounds red.smooth d.D)
  (hr : d.NoDouble)

include hp hnon ht hb hr

theorem OrdinaryData.joint (p : d.OrdinaryData) (hn : p.representative.n = p.parameters.n)
    (h : p.parameters.RootSpaces) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  let := red.domain
  let := p.cartan_finiteType h ht hr
  exact p.of_roots red hp hnon ht hb hn h.support hr

namespace RootGroups.RootSpaces
variable {p : d.RootGroups} (h : p.RootSpaces)
include h

theorem joint (sections : ∀ i : d.Λ, G.Induced d.weights i.val ≠ ⊥)
    (lower : d.OrdinaryLower) : G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  let := red.domain
  exact (h.ordinaryOfLower ht sections lower).joint red hp hnon ht hb hr rfl h

theorem joint_of_model {B L ι : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup L]
    {H : AffineGroup ℚ B} {S : H.Torus F.rank} {D : Model K L B A ι}
    (model : IntegralHopf D S F.T) (weyl : d.WeylInput S) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  let := red.domain
  exact (h.geometricOrdinary ht model weyl).joint red hp hnon ht hb hr rfl h

end RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag.Data
