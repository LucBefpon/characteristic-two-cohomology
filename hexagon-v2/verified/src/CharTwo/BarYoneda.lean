import CharTwo.BarGroupResolution
import CharTwo.BarYonedaNatural
import CharTwo.BarYonedaRational

/-!
# Yoneda self-extensions of the trivial first-kernel representation

Each positive degree is the quotient of exact sequences by zigzags
fixing the two trivial endpoints. The comparison with the manuscript
ring respects splicing, Baer addition and restriction along group
homomorphisms, including inseparable maps.
-/
namespace CharTwo.AffineGroup
open Bar.Yoneda Bar.Yoneda.Extension
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (G : AffineGroup K A) {p q : ℕ}

attribute [local instance] finite_first finite_dist

abbrev YonedaExt := Total G.aug
abbrev YonedaDegree := Classes G.aug

/-- Direct sum comparison with the normalized bar cup algebra. -/
def yonedaBar : G.YonedaExt ≃ₐ[K] G.H := Total.comparison G.aug

/-- The degreewise bijection, retaining exactly the sequence relation. -/
def yonedaDegree (q : ℕ) : G.YonedaDegree q ≃ ↥(G.Hq q) := equiv G.aug q

theorem yoneda_incl (x : G.YonedaDegree q) :
    G.yonedaBar (Total.incl x) = (G.yonedaDegree q x).val := Total.comparison_incl x

theorem yoneda_multiply (x : G.YonedaDegree p) (y : G.YonedaDegree q) :
    (G.yonedaDegree (p+q) (multiply x y)).val =
      (G.yonedaDegree p x).val * (G.yonedaDegree q y).val := equiv_multiply x y

theorem yoneda_splice (e : Self G.aug p) (d : Self G.aug q) :
    G.yonedaBar (Total.incl (positive (e.splice d)).project) =
      G.yonedaBar (Total.incl (positive e).project) * G.yonedaBar (Total.incl (positive d).project) := by
  rw [Total.incl_splice,map_mul]

theorem yoneda_baer (e d : Self G.aug p) :
    G.yonedaBar (Total.incl (positive (e.baer d)).project) =
      G.yonedaBar (Total.incl (positive e).project) + G.yonedaBar (Total.incl (positive d).project) := by
  rw [Total.incl_baer,map_add]

theorem yoneda_projection (x : G.YonedaExt) (q : ℕ) :
    Bar.component K G.Aug q (G.yonedaBar x) = (G.yonedaDegree q (x.coeff q)).val :=
  Total.component_comparison _ _ _

/-- Direct comparison with the equivariant injective-resolution model. -/
def yonedaDerived : G.YonedaExt ≃ₐ[K] G.FirstExt := G.yonedaBar.trans G.barExt

theorem yoneda_derived_cycle (x : Extension G.aug q) (z : Cycle G.aug) (h : x.Checks z) :
    G.yonedaDerived (Total.incl x.project) =
      Bar.Resolution.homotopyClass G.aug (Bar.Resolution.liftCycles G.aug z) := by
  change G.barExt (G.yonedaBar (Total.incl x.project)) = G.barExt (Bar.cls K G.Aug z)
  rw [G.yoneda_incl]
  exact congrArg G.barExt h.value_eq

namespace Hom
variable {G} {J : AffineGroup K B} (f : G.Hom J)

def pullYoneda : J.YonedaExt →ₐ[K] G.YonedaExt := Total.restrict f.first.dual f.first.dual_aug

theorem pullYoneda_sequence (x : Extension J.aug q) :
    f.pullYoneda (Total.incl x.project) =
      Total.incl (x.restrict f.first.dual f.first.dual_aug).project :=
  Total.restrict_project _ _ x

theorem pullYoneda_natural (x : J.YonedaExt) :
    G.yonedaBar (f.pullYoneda x) = f.pullH (J.yonedaBar x) :=
  Total.comparison_restrict _ _ x

end Hom
end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.yonedaBar
#print axioms CharTwo.AffineGroup.yoneda_multiply
#print axioms CharTwo.AffineGroup.yoneda_splice
#print axioms CharTwo.AffineGroup.yoneda_baer
#print axioms CharTwo.AffineGroup.Hom.pullYoneda_sequence
