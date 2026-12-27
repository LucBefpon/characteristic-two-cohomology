import PhaseTwo.NormalOrbitFiltered
import PhaseTwo.NormalOrbitComponent
import PhaseTwo.NormalOrbitRank

/-! # Tests on actual subquotients of the ground filtration -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B} {m : ℤ}
    [Field E] [Algebra K E] [CharP E 2]
open HeightField HeightKernel Isotypic

variable {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {σ : (splitTorus E F.rank).Hom (G.extendField E)}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
open GaloisLayer

namespace Marked
variable (z : Marked red X d m) (u : z.ground.I) {P Q : Submodule K B}

abbrev Factor (P Q : Submodule K B) :=
  GaloisFiltration.Factor X.rep z.ground.pair.layer P Q (z.ground.space u)

def Rational (p : z.Factor u P Q) : Prop :=
  ∃ (U : G.Representation P) (V : G.Representation Q)
      (T : G.Representation (z.ground.space u)),
    U.TestMap X.rep P.subtype ∧ V.TestMap X.rep Q.subtype ∧
    T.TestMap z.ground.pair.layer (z.ground.space u).subtype ∧
    UniversalExact U V T (Submodule.inclusion p.le) p.map ∧
    ∀ (i : {l : ↥z.split.support // z.group.index l = u}) (R : Type)
        [CommRing R] [Algebra K R] [Algebra E R] [IsScalarTower K E R]
        (g : (G.extendField E).Point R) (x : R ⊗[K] z.ground.space u),
      (z.split.cells.act i.val).onTest R g (z.group.extendedComponent u i R x) =
        z.group.extendedComponent u i R (T.onTest R (G.restrictPoint E R g) x)

omit [CharP L 2] in
theorem rational (p : z.Factor u P Q) : z.Rational u p := by
  obtain ⟨U,V,T,hu,hv,ht,he⟩ := p.rational
  exact ⟨U,V,T,hu,hv,ht,he,fun i _ _ _ _ _ g x => z.group.component_test u ht i g x⟩

include hs in
theorem quotient_rank (i : ↥z.split.support) (p : z.Factor (z.group.index i) P Q) :
    Module.finrank K (Q ⧸ (P.comap Q.subtype)) =
      Fintype.card {l : ↥z.split.support // z.group.index l = z.group.index i} *
        Module.finrank L (d.nabla i.val.val) :=
  p.quotient.finrank_eq.trans (z.group.space_rank_eq hs (red.extendField E) i)

end Marked

omit [CharP L 2] in
theorem Filtered.orbit_factor (f : Filtered red X d) (m : ℤ) (u : (f.marked m).ground.I) :
    ∃! n, Step (fun i => (f.marked i).ground)
        (f.series.stage n) (f.series.stage (n+1)) ⟨m,u⟩ ∧
      ∃ p : (f.marked m).Factor u (f.series.stage n) (f.series.stage (n+1)),
        (f.marked m).Rational u p := by
  obtain ⟨n,h,hu⟩ := f.series.every ⟨m,u⟩
  obtain ⟨p⟩ := h.1
  exact ⟨n,⟨h,p,(f.marked m).rational u p⟩,fun k hk => hu k hk.1⟩

end PhaseTwo.NormalOrbit
