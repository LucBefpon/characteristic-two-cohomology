import PhaseTwo.CartanDescription
import PhaseTwo.GaloisFiltrationFull

/-! # Recovering an actual sequence of rational subquotients from the canonical summands -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
open CohomologyHeight HeightField GaloisFiltration

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [CommRing R] [Algebra K R]
    {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {U : Increasing K R} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : G.frobeniusTwist.AlgebraAction U.Gr} {Z : G.AlgebraAction U.Gr}
    {D : ℕ → Submodule K R} {red : G.Reductive}
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    {hs : UpperField.Matches F σ} [FiniteDimensional K E] [IsGalois K E]
    {u : Chart Z U.grade (fun q => symbols U (D q)) d}
    (p : Description u red hs Y)

def columns : Columns U Y D E d.Λ :=
  ⟨u.system red hs,fun i => d.height i.val,d.charDegree,p.rational,p.height,p.degree⟩

theorem filtration (b : GaloisFiltration.Basis U X Y D) : (columns p).Full X :=
  GaloisFiltration.full b (u.system red hs) p.rational p.height p.degree

end
end PhaseTwo.WeightBlock
