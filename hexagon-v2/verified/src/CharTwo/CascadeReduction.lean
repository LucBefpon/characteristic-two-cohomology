import CharTwo.CascadeAssembly
import CharTwo.LocalCommuting
import CharTwo.SymbolCascadeGeometry

/-!
# Joint reduction with the ordinary orbit and local chart constructed

The independent local chart and flag calculations here use exactly
the same parameters. In particular the open cell, the first jet and
the root-quadratic computation refer to a single product in G.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Vertex Symbol Symbol.Integral
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  [Algebra.FiniteType K d.Cartan]
  (red : G.Reductive) (hp : Free.RegularPairing K d.degreePart)
  (hnon : d.roots.Nonempty) (ht : F.T.SelfCentralizing) (hb : F.T.RootBounds red.smooth d.D)

include hp hnon ht hb

theorem OrdinaryData.of_roots (p : d.OrdinaryData) (hn : p.representative.n = p.parameters.n)
    (hs : d.RootSupport) (hr : d.NoDouble) :
    G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth := by
  obtain ⟨a,ha,hc⟩ := p.parameters.commuting_cascade hs hnon
  obtain ⟨l,hi⟩ := p.parameters.separate hs hr
  exact p.theorems (hs.strong _) hn red hp ha hi ht hc hb

namespace RootGroups.RootSpaces
variable {p : d.RootGroups} (h : p.RootSpaces)
  {B L ι : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup L]
  {H : AffineGroup ℚ B} {S : H.Torus F.rank} {D : Model K L B A ι}
  (model : IntegralHopf D S F.T) (weyl : d.WeylInput S)

include h model weyl in
theorem of_model : G.TheoremAAt red.smooth ∧ d.TheoremBAt red.smooth :=
  by
    let := red.domain
    obtain ⟨a,ha,hc⟩ := p.commuting_cascade h.support hnon
    obtain ⟨l,hi⟩ := p.separate_of_nonzero h.support
      (fun _ ha => h.plus_nonzero ha) (fun _ ha => h.minus_nonzero ha)
    exact (h.geometricOrdinary ht model weyl).theorems (h.support.strong p)
      rfl red hp ha hi ht hc hb

end RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag.Data
