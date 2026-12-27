import PhaseTwo.ManuscriptNormalAverage

/-!
# The two-torsion test point and the invariant integral on the covering kernel

The coefficient of zero implements the invariant functional even on the
infinitesimal part. The point defined by the quotient of characters by
doubling is an actual point of the full kernel with square one.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}

open AddMonoidAlgebra
variable {M : Type} [AddCommGroup M]

def coeffZero (K M : Type) [Field K] [AddCommGroup M] : AddMonoidAlgebra K M →ₗ[K] K where
  toFun b := b.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_single_zero (u : M) :
    coeffZero K M (single u 1) = if u = 0 then 1 else 0 := by
  change (single u (1:K)).coeff 0 = _
  simp [coeff_single,Finsupp.single_apply]

def doubles (M : Type) [AddCommGroup M] : Submodule ℤ M :=
  ((2 : ℕ) • (LinearMap.id : M →ₗ[ℤ] M)).range

theorem mem_doubles (m : M) : m ∈ doubles M ↔ ∃ n, n+n = m := by
  change (∃ n : M, (2:ℕ) • n = m) ↔ _
  simp only [two_nsmul]

variable [IsAlgClosed K]

theorem integral (d : F.Data) :
    Integral (RootKernel.group d) (coeffZero K (KernelChars d)) := by
  intro S _ _ c a s
  let X := RootKernel.group d
  induction a using AddMonoidAlgebra.induction_on with
  | of u =>
    change slice _ ((_ * _ : X.Point (KernelAlgebra d ⊗[K] S)).eval (single u 1) * _) =
      coeffZero K _ (single u 1) • s
    rw [RootKernel.monomial_mul]
    change slice _ (((single u 1 ⊗ₜ[K] (1:S)) * ((1:KernelAlgebra d) ⊗ₜ[K] c.eval (single u 1))) *
      ((1:KernelAlgebra d) ⊗ₜ[K] s)) = _
    rw [tmul_mul_tmul,tmul_mul_tmul,mul_one,mul_one,one_mul,slice_tmul,coeff_single_zero]
    by_cases h : u = 0
    · subst u
      change _ • (c.eval 1 * s) = _
      rw [map_one,one_mul]
    rw [ite_eq_right h,zero_smul,zero_smul]
  | add x y hx hy => rw [map_add,add_mul,map_add,hx,hy,map_add,add_smul]
  | smul k x hx => rw [map_smul,smul_mul_assoc,map_smul,hx,map_smul,smul_assoc]

abbrev Half (M : Type) [AddCommGroup M] := M ⧸ doubles M

def twoPoint (d : F.Data) :
    (RootKernel.group d).Point (AddMonoidAlgebra K (Half (KernelChars d))) :=
  ⟨mapDomainAlgHom K K (doubles (KernelChars d)).mkQ.toAddMonoidHom⟩

theorem twoPoint_monomial (u : KernelChars d) :
    (twoPoint d).eval (single u 1) = single (Submodule.Quotient.mk u) 1 := by
  apply AddMonoidAlgebra.ext
  change Finsupp.mapDomain (doubles (KernelChars d)).mkQ (Finsupp.single u (1:K)) = _
  rw [Finsupp.mapDomain_single,coeff_single]
  rfl

theorem square_point (d : F.Data) : twoPoint d ^ 2 = 1 := by
  rw [sq]
  apply Point.ext
  apply AlgHom.ext
  intro a
  induction a using AddMonoidAlgebra.induction_on with
  | of u =>
    change (_ * _ : (RootKernel.group d).Point _).eval (single u 1) = (1 : (RootKernel.group d).Point _).eval (single u 1)
    rw [RootKernel.monomial_mul,Point.one_eval,RootKernel.counit,map_one,twoPoint_monomial,
      single_mul_single,mul_one,← Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero _).mpr ((mem_doubles _).mpr ⟨u,rfl⟩)]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | smul k x hx => rw [map_smul,map_smul,hx]

end
end PhaseTwo.ManuscriptNormal
