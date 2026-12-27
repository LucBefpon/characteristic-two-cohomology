import CharTwo.Fields

/-!
# Testing geometric reducedness on arbitrary reduced algebras

If a finite type k-algebra becomes reduced over an algebraic closure,
its tensor product over k with any reduced algebra is reduced. We give
a coefficient argument, including the non-Noetherian case for the
second algebra. In particular both manuscript reductions have this
property for every connected reductive group in characteristic two.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


open Algebra.TensorProduct
variable {L M : Type} [Field L] [Algebra K L] [Field M] [Algebra K M]

theorem zero_of_geometric_points [IsReduced R] {x : R}
    (h : ∀ (D : Type) [Field D] [Algebra K D] [IsAlgClosed D] (f : R →ₐ[K] D), f x = 0) :
    x = 0 := by
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro P hp
  let : P.IsPrime := hp
  let E := FractionRing (R ⧸ P)
  let D := AlgebraicClosure E
  let j := (algebraMap E D).comp (algebraMap (R ⧸ P) E)
  have hj : Function.Injective j :=
    (algebraMap E D).injective.comp (IsFractionRing.injective (R ⧸ P) E)
  let r := j.comp (Ideal.Quotient.mk P)
  let : Algebra K D := (r.comp (algebraMap K R)).toAlgebra
  let f : R →ₐ[K] D := { __ := r, commutes' _ := rfl }
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact hj ((h D f).trans (map_zero j).symm)

theorem points_reduce
    (h : ∀ (D : Type) [Field D] [Algebra K D] [IsAlgClosed D], IsReduced (D ⊗[K] A))
    [IsReduced R] : IsReduced (R ⊗[K] A) := by
  constructor
  intro z hz
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  rw [map_zero]
  apply zero_of_geometric_points (K := K)
  intro D _ _ _ f
  let := h D
  have he := (hz.map (Algebra.TensorProduct.map f (AlgHom.id K A))).eq_zero
  change f.toLinearMap (Bar.FiniteGroup.slice u z) = _
  rw [← Bar.FiniteGroup.slice_map u f.toLinearMap]
  change Bar.FiniteGroup.slice u (Algebra.TensorProduct.map f (AlgHom.id K A) z) = _
  rw [he,map_zero]

theorem closed_reduce [Algebra.FiniteType K A] [IsAlgClosed L] [Algebra L M] [IsScalarTower K L M]
    (h : IsReduced (L ⊗[K] A)) : IsReduced (M ⊗[K] A) := by
  constructor
  intro z hz
  have hs (u : M →ₗ[L] L) :
      TensorProduct.map (u.restrictScalars K) (LinearMap.id (R := K) (M := A)) z = 0 := by
    apply IsNilpotent.eq_zero
    apply (Vertex.vanishes_iff_radical L ⊥ _).mp
    intro f _
    let g := (IsScalarTower.toAlgHom K L M).comp (Scalar.restrict L f)
    have he (t : M ⊗[K] A) :
        f (TensorProduct.map (u.restrictScalars K) (LinearMap.id (R := K) (M := A)) t) =
          u (productMap (AlgHom.id K M) g t) := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
      | tmul m a =>
        rw [TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.restrictScalars_apply,
          productMap_apply_tmul]
        change f (u m ⊗ₜ[K] a) = u (m * algebraMap L M (f (1 ⊗ₜ[K] a)))
        have ht : u m ⊗ₜ[K] a = u m • ((1 : L) ⊗ₜ[K] a) := by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
        rw [ht,map_smul,mul_comm m,
          ← Algebra.smul_def,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [he,(hz.map _).eq_zero,map_zero]
  apply Bar.FiniteGroup.slice_ext_right
  intro v
  rw [map_zero]
  apply Representation.dual_ext (K := L)
  intro u
  have he := congrArg (Bar.FiniteGroup.slice v) (hs u)
  rw [Bar.FiniteGroup.slice_map,map_zero] at he
  exact he.trans (map_zero u).symm

theorem reduced_tensor [Algebra.FiniteType K A] [IsReduced R]
    (h : IsReduced (AlgebraicClosure K ⊗[K] A)) : IsReduced (R ⊗[K] A) := by
  apply points_reduce
  intro D _ _ _
  let f : AlgebraicClosure K →ₐ[K] D := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) D := f.toRingHom.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) D :=
    IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact closed_reduce h

/-- The two reductions remain reduced over arbitrary reduced coefficient
algebras. In particular no algebraicity assumption is needed for base change. -/
theorem reductions [CharP K 2] [Algebra.FiniteType K A] [IsReduced R] (red : G.Reductive) :
    IsReduced (R ⊗[K] G.Cone) ∧ IsReduced (R ⊗[K] G.Involutions) := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨hc,hi⟩ := G.geometric_reductions red (AlgebraicClosure K)
  exact ⟨reduced_tensor hc,reduced_tensor hi⟩

end
end CharTwo.Geometric
