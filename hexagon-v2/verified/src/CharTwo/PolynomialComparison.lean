import CharTwo.PBW
import CharTwo.BarNaturality

/-!
# The polynomial model on the nose for first Frobenius kernels

This establishes the multiplicative bar comparison for all finite type
affine group schemes over a field of characteristic two, including nonsmooth
ones. PBW and compatibility with the associative square are theorems here.
All gradings are by the original cohomological degree.
-/
namespace CharTwo.AffineGroup
open MvPolynomial
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
  (G : AffineGroup K A)

/-- The isomorphism is induced by the diagonal of normalized bar cochains. -/
def comparison : G.H ≃ₐ[K] G.polyD.H :=
  Bar.comparison G.model.v G.polyD G.pbw G.model.squareCompatible

theorem comparison_cls (f : Bar.cycles K G.Aug) :
    G.comparison (Bar.cls K G.Aug f) =
      G.polyD.cls (Bar.diagonalCycles G.model.v G.polyD G.model.squareCompatible f) := rfl

theorem comparison_degree (n : ℕ) :
    (G.Hq n).map G.comparison.toLinearMap =
      G.polyD.piece (homogeneousSubmodule G.Index K n) :=
  Bar.comparison_degree G.model.v G.polyD G.pbw G.model.squareCompatible n

theorem comparison_mem_iff (n : ℕ) (x : G.H) :
    G.comparison x ∈ G.polyD.piece (homogeneousSubmodule G.Index K n) ↔ x ∈ G.Hq n := by
  rw [← G.comparison_degree]
  exact ⟨fun ⟨y, hy, he⟩ => G.comparison.injective he ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- Commutativity of cup products follows from the polynomial comparison. -/
instance cupCommRing : CommRing G.H where
  __ := (inferInstance : Ring G.H)
  mul_comm x y := G.comparison.injective (by rw [map_mul, map_mul]; exact _root_.mul_comm (G.comparison x) (G.comparison y))

theorem H_finiteType : Algebra.FiniteType K G.H :=
  G.polyD.cohomology_finiteType.equiv G.comparison.symm

theorem evalH_compare (x : G.H) : G.evalH x = G.polyD.eval (G.comparison x) := rfl

theorem evalH_ker : RingHom.ker G.evalH = nilradical G.H := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical, evalH_compare, G.polyD.eval_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => h.map G.comparison⟩
  have h' := IsNilpotent.map h G.comparison.symm
  rw [AlgEquiv.symm_apply_apply] at h'
  exact h'

theorem evalH_injective_iff : Function.Injective G.evalH ↔ IsReduced G.H := by
  have eq (x : G.H) : G.evalH x = 0 ↔ IsNilpotent x := by
    rw [← RingHom.mem_ker, G.evalH_ker, mem_nilradical]
  constructor
  · exact fun h => ⟨fun x hx => (injective_iff_map_eq_zero _).mp h x ((eq x).mpr hx)⟩
  · exact fun _ => (injective_iff_map_eq_zero _).mpr fun x hx => ((eq x).mp hx).eq_zero

theorem evalH_squares (b : G.Cone) : ∃ x : G.H, G.evalH x = b ^ 2 := by
  obtain ⟨z, hz⟩ := G.polyD.square_in_range b
  exact ⟨G.comparison.symm z, by rw [G.evalH_compare, AlgEquiv.apply_symm_apply, hz]⟩

theorem evalH_finite : RingHom.Finite G.evalH.toRingHom := by
  let := G.evalH.toRingHom.toAlgebra
  let : IsScalarTower K G.H G.Cone :=
    IsScalarTower.of_algebraMap_eq fun c => (G.evalH.commutes c).symm
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType G.H G.Cone := Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have : Algebra.IsIntegral G.H G.Cone := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := G.evalH_squares x
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [← hy]
    exact isIntegral_algebraMap (x := y)
  exact Algebra.IsIntegral.finite

namespace Hom
variable {G} {H : AffineGroup K B} {L : AffineGroup K C} (f : G.Hom H)

/-- Entries of the differential in the two Lie bases. -/
def matrix (i : G.Index) (j : H.Index) : K := H.lieBasis.repr (f.tangent (G.lieBasis i)) j

theorem augMap_basis (i : G.Index) :
    f.augMap (G.model.v i) = ∑ j, f.matrix i j • H.model.v j := by
  change f.augMap (G.generator (G.lieBasis i)) = _
  rw [f.augMap_generator]
  exact (H.model.expand _).symm

/-- The usual pullback of polynomial functions by the differential. -/
def pullQ : H.Q →ₐ[K] G.Q := Bar.substitute f.matrix

theorem pullQ_X (j : H.Index) : f.pullQ (X j) =
    ∑ i, X i * MvPolynomial.C (f.matrix i j) := Bar.substitute_X _ _

theorem pullQ_d (p : H.Q) : G.polyD.d (f.pullQ p) = f.pullQ (H.polyD.d p) :=
  Bar.substitute_chain G.model.v H.model.v f.augMap f.matrix f.augMap_basis
    G.polyD H.polyD G.model.squareCompatible H.model.squareCompatible
    (Bar.PBW.diagonal_surjective _ H.pbw) p

theorem comparison_natural (x : H.H) :
    G.comparison (f.pullH x) =
      H.polyD.map G.polyD f.pullQ f.pullQ_d (H.comparison x) :=
  Bar.comparison_natural G.model.v H.model.v f.augMap f.matrix f.augMap_basis
    G.polyD H.polyD G.model.squareCompatible H.model.squareCompatible G.pbw H.pbw x

end Hom
end
end CharTwo.AffineGroup
