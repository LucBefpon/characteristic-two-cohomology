import PhaseTwo.DerivedCoverKernelOrder

/-!
# The product-of-coroot kernel as a diagonalizable affine group scheme
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Highest CharTwo.PhaseTwo.AC CharTwo.AffineGroup.Cartier
open _root_.PhaseTwo.Derived

variable {F : G.Flag} {d : F.Data} {a : F.P}

variable [IsAlgClosed K]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {B : Type} [CommRing B] [Algebra K B]

namespace RootKernel

def extend (d : F.Data) (e : R →ₐ[K] S) :
    (scTorusMap d R).ker →* (scTorusMap d S).ker where
  toFun z := ⟨fun i => Units.map e.toRingHom.toMonoidHom (z.val i),by
    rw [MonoidHom.mem_ker,← scTorusMap_natural,show scTorusMap d R z.val = 1 from z.property,map_one]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

def functor (d : F.Data) : GroupFunctor K where
  obj R _ _ := (scTorusMap d R).ker
  group _ _ _ := inferInstance
  map e := extend d e
  id _ _ _ _ := Subtype.ext (funext fun _ => Units.ext rfl)
  comp _ _ _ := Subtype.ext (funext fun _ => Units.ext rfl)

def coordinates (p : RepresentsKernel d B) : (functor d).Coordinates B where
  chart R _ _ := Equiv.ofBijective (p.point R) (p.bijective R)
  natural e x := Subtype.ext (p.natural e x)

def group (d : F.Data) : AffineGroup K (KernelAlgebra d) :=
  (coordinates (kernelRepresentation d)).groupScheme

def points (d : F.Data) (R : Type) [CommRing R] [Algebra K R] :
    (group d).Point R ≃* (scTorusMap d R).ker :=
  (coordinates (kernelRepresentation d)).points R

theorem monomial (x : (group d).Point R) (u : Node d → ℤ) :
    x.eval (AddMonoidAlgebra.single (Submodule.Quotient.mk u) 1) =
      ((monomials (points d R x).val u).toMul : R) := by
  let f := charPoints K (KernelChars d) R x.eval
  change _ = ((monomials (kernelCoordinates d R f) u).toMul : R)
  rw [kernelCoordinates_eval]
  exact (charPoints_apply x.eval _).symm

theorem monomial_mul (x y : (group d).Point R) (q : KernelChars d) :
    (x*y).eval (AddMonoidAlgebra.single q 1) =
      x.eval (AddMonoidAlgebra.single q 1) * y.eval (AddMonoidAlgebra.single q 1) := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (restriction d).range q
  have hm (z w : Node d → Rˣ) : monomials (z*w) u = monomials z u + monomials w u := by
    change ∑ i, u i • (Additive.ofMul (z i) + Additive.ofMul (w i)) =
      (∑ i, u i • Additive.ofMul (z i)) + ∑ i, u i • Additive.ofMul (w i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => zsmul_add _ _ _
  rw [monomial,monomial,monomial,map_mul,Subgroup.coe_mul,hm]
  rfl

open scoped TensorProduct
open Algebra.TensorProduct

theorem coproduct (q : KernelChars d) :
    (group d).Δ (AddMonoidAlgebra.single q 1) =
      AddMonoidAlgebra.single q 1 ⊗ₜ[K] AddMonoidAlgebra.single q 1 := by
  rw [← universal_product,monomial_mul]
  change (AddMonoidAlgebra.single q 1 ⊗ₜ[K] (1 : KernelAlgebra d)) *
    ((1 : KernelAlgebra d) ⊗ₜ[K] AddMonoidAlgebra.single q 1) = _
  rw [tmul_mul_tmul,mul_one,one_mul]

theorem counit (q : KernelChars d) :
    (group d).ε (AddMonoidAlgebra.single q 1) = 1 := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (restriction d).range q
  change (1 : (group d).Point K).eval _ = 1
  rw [monomial,map_one]
  have h : monomials (1 : Node d → Kˣ) u = 0 := by
    change ∑ i, u i • (0 : Additive Kˣ) = 0
    simp
  rw [Subgroup.coe_one,h]
  rfl

theorem antipode (q : KernelChars d) :
    (group d).σ (AddMonoidAlgebra.single q 1) = AddMonoidAlgebra.single (-q) 1 := by
  have h := (group d).antipode (AddMonoidAlgebra.single q 1)
  rw [coproduct,productMap_apply_tmul,AlgHom.id_apply,counit,map_one] at h
  have hu : (AddMonoidAlgebra.single q 1 : KernelAlgebra d) *
      AddMonoidAlgebra.single (-q) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,mul_one]
    rfl
  exact left_inv_eq_right_inv h hu

end RootKernel
end
end PhaseTwo.DerivedCover

