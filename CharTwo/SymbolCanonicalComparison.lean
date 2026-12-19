import CharTwo.SymbolCanonicalExt
import CharTwo.SymbolCanonicalDual

/-!
# The canonical shift for ordinary and derived cohomology

The algebra comparison with derived endomorphisms preserves the
cohomological grading and conjugation. The induced comparison of graded
canonical modules preserves invariant free generators with their exact
degree, including the dimension-zero case.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open Canonical
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

theorem Canonical.GradingEquiv.equivariant_shift (d : GradingEquiv U V)
    (hx : Graded U X) (hy : Graded V Y) (h : X.Equivariant Y d.e.toAlgHom) (D : ℕ) (p : ℤ) :
    hy.FixedGenerator D p ↔ hx.FixedGenerator D p :=
  d.fixed_generator_iff hx hy (fun g a => AffineGroup.AlgebraAction.Equivariant.on_act h g a) D p

namespace AffineGroup
variable [CharP K 2] [Algebra.FiniteType K A] (G)

/-- Apply the canonical shift from cup cohomology to any graded
rational algebra model via an equivariant algebra isomorphism. -/
theorem canonicalShift_model (d : GradingEquiv G.cupGrading V)
    (hy : Graded V Y) (h : G.cupAction.Equivariant Y d.e.toAlgHom) (D : ℕ) :
    hy.FixedGenerator D D ↔ G.CanonicalShift D :=
  d.equivariant_shift G.cupAction_graded hy h D D

def extCanonicalEquiv : GradingEquiv G.cupGrading G.extGrading :=
  ⟨G.barExt, G.barExt_degree_iff⟩

theorem extCanonicalShift_iff (D : ℕ) : G.ExtCanonicalShift D ↔ G.CanonicalShift D :=
  G.canonicalShift_model G.extCanonicalEquiv G.extAction_graded G.bar_to_ext D

theorem extCanonicalShift {D : ℕ} (h : G.CanonicalShift D) : G.ExtCanonicalShift D :=
  (G.extCanonicalShift_iff D).mpr h

end AffineGroup
end
end CharTwo
