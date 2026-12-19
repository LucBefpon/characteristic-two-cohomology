import CharTwo.SymbolCanonicalGlobal
import CharTwo.SymbolCanonicalShift

/-!
# The explicit shifted-module isomorphisms of Theorem B

The degreewise generator formulation and the isomorphism of actual
graded direct sums over the cohomology ring are equivalent. Both hold
for derived Ext itself, with the same shift as for normalized cochains.
-/
namespace CharTwo
noncomputable section
open Canonical AffineGroup
set_option autoImplicit false
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {Y : G.AlgebraAction R} {U : IndexedAlgebra K R ℤ}

theorem Canonical.Graded.module_shift_iff (h : Graded U Y)
    (L : Internal U) (D : ℕ) (p : ℤ) : h.ModuleShift L D p ↔ h.FixedGenerator D p := by
  refine ⟨?_,fun hw => hw.module_shift L⟩
  rintro ⟨w,M,_,e,Z,hw,_,_,he,_,hz,hco,_⟩
  refine ⟨w,hw,fun g => ?_⟩
  have hfix : Representation.onPoints Z g (e 1) = e 1 := by
    change Bar.FiniteGroup.slice g.eval.toLinearMap (Z.coact (e 1)) = e 1
    rw [hco,Bar.FiniteGroup.slice_simple,show g.eval.toLinearMap 1 = 1 from map_one g.eval,one_smul]
  rw [←he,←hz,hfix]

namespace AffineGroup
variable [CharP K 2] [Algebra.FiniteType K A]

theorem cup_module_shift_iff (G : AffineGroup K A) (D : ℕ) :
    G.cupAction_graded.ModuleShift G.cupInternal D D ↔ G.CanonicalShift D :=
  G.cupAction_graded.module_shift_iff G.cupInternal D D

theorem ext_module_shift_iff (G : AffineGroup K A) (D : ℕ) :
    G.extAction_graded.ModuleShift G.extInternal D D ↔ G.ExtCanonicalShift D :=
  G.extAction_graded.module_shift_iff G.extInternal D D

namespace Flag.Data
variable [IsAlgClosed K] {F : G.Flag} (d : F.Data)

theorem cup_module_shift (red : G.Reductive) :
    G.cupAction_graded.ModuleShift G.cupInternal d.D d.D :=
  (G.cup_module_shift_iff d.D).mpr (d.both red).2.canonical

theorem derived_module_shift (red : G.Reductive) :
    G.extAction_graded.ModuleShift G.extInternal d.D d.D :=
  (G.ext_module_shift_iff d.D).mpr (d.derived_shift red)

theorem model_module_shift (red : G.Reductive) (e : GradingEquiv G.cupGrading U)
    (h : G.cupAction.Equivariant Y e.e.toAlgHom) (L : Internal U) :
    (e.graded G.cupAction_graded h).ModuleShift L d.D d.D :=
  (d.model_shift red e _ h).module_shift L

end Flag.Data
end AffineGroup
end

#print axioms Canonical.Generates.sectionsEquiv
#print axioms Canonical.Generates.section_multiplication
#print axioms Canonical.SectionMultiplication.unique
#print axioms Canonical.Generates.section_representation
#print axioms Canonical.Graded.FixedGenerator.module_shift
#print axioms Canonical.Graded.module_shift_iff
#print axioms AffineGroup.cup_module_shift_iff
#print axioms AffineGroup.ext_module_shift_iff
#print axioms AffineGroup.Flag.Data.cup_module_shift
#print axioms AffineGroup.Flag.Data.derived_module_shift
#print axioms AffineGroup.Flag.Data.model_module_shift

end CharTwo
