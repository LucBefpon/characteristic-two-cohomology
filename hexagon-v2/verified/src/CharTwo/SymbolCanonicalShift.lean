import CharTwo.SymbolCanonicalComparison
import CharTwo.FlagComparison

/-!
# The shift of Theorem B on any equivariantly equivalent model

The degree is the manuscript's dimension D, with no rescaling. In
particular this computes the shift for derived endomorphisms of the
trivial first-kernel representation modulo homotopy.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Canonical
noncomputable section
set_option autoImplicit false
variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ} {Y : G.AlgebraAction R}

theorem model_shift (red : G.Reductive) (e : GradingEquiv G.cupGrading U)
    (hy : Graded U Y) (h : G.cupAction.Equivariant Y e.e.toAlgHom) :
    hy.FixedGenerator d.D d.D :=
  (G.canonicalShift_model e hy h d.D).mpr (d.both red).2.canonical

theorem derived_shift (red : G.Reductive) : G.ExtCanonicalShift d.D :=
  G.extCanonicalShift (d.both red).2.canonical

end
end CharTwo.AffineGroup.Flag.Data
