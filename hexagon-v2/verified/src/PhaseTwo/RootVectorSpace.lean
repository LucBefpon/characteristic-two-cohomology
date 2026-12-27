import PhaseTwo.RootVector
import PhaseTwo.GaloisProjectionRange

/-! # Intrinsic weight spaces of the Lie algebra of a split torus chart -/

namespace PhaseTwo.RootVector
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
open CharTwo.Lattice
open KernelField
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [IsAlgClosed L] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    {a : F.P} {v : (G.extendField L).lie}

/-- The Lie weight submodule is defined on the ground coordinates by
projection along the given homomorphism from the split torus. -/
def space {r : ℕ} (σ : (splitTorus K r).Hom G) (a : Lattice r) : Submodule K G.lie where
  carrier := {z | ∀ b, z.val.lin (NormalSplit.project σ G.conjugation (-a) b) = z.val.lin b}
  zero_mem' _ := rfl
  add_mem' {_x _y} hx hy b := congrArg₂ (· + ·) (hx b) (hy b)
  smul_mem' c _x hx b := congrArg (c * ·) (hx b)

omit [CharP L 2] [IsAlgClosed L] in
theorem slice_equiv (p : L →ₗ[K] K) (x : L ⊗[K] G.lie) :
    HeightConjugate.slice p (lieEquiv G L x) = CharTwo.slice p x := by
  apply Subtype.ext
  apply Dual.ext
  intro b
  rw [HeightConjugate.slice_eval]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,Submodule.coe_add,Dual.lin_add,LinearMap.add_apply,map_add,hx,hy,
      map_add,Submodule.coe_add,Dual.lin_add,LinearMap.add_apply]
  | tmul c z =>
    rw [lieEquiv_tmul,slice_tmul]
    change p (c * (vector L z).val.lin (1 ⊗ₜ[K] b)) = p c * z.val.lin b
    rw [vector_eval,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

include hs

theorem mem_space (d : F.Data) (z : G.lie) :
    z ∈ space σ a ↔ F.T.Weight a (vector L z) := by
  constructor
  · intro hz
    apply of_projected d
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul c x =>
      rw [← Scalar.smul_one,map_smul,map_smul,map_smul,projection hs,
        vector_eval,vector_eval,hz x]
  intro hz b
  apply (algebraMap K L).injective
  rw [← vector_eval,← vector_eval,← projection hs d,projected d hz]

theorem base_change (d : F.Data) (a : F.P) :
    ((space σ a).baseChange L).map (lieEquiv G L).toLinearMap =
      d.weights.eig (G.extendField L).localAction a := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
    | tmul c z =>
      rw [LinearMap.baseChange_tmul,LinearEquiv.coe_coe,lieEquiv_tmul]
      exact Submodule.smul_mem _ _ (d.adEig.mpr ((mem_space hs d _).mp z.property))
  intro y hy
  refine ⟨(lieEquiv G L).symm y,?_,(lieEquiv G L).apply_symm_apply y⟩
  apply (GaloisProjection.submodule_iff _ _).mpr
  intro p
  rw [← slice_equiv,LinearEquiv.apply_symm_apply,mem_space hs d]
  exact slice_weight hs d (d.adEig.mp hy) p

theorem finrank (d : F.Data) (a : F.P) :
    Module.finrank K (space σ a) =
      Module.finrank L (d.weights.eig (G.extendField L).localAction a) := by
  rw [← base_change hs d]
  let e := lieEquiv G L
  let b := (GaloisProjection.changeEquiv (space σ a) ((space σ a).baseChange L) rfl).trans
    (Submodule.equivMapOfInjective e.toLinearMap e.injective ((space σ a).baseChange L))
  exact (b.finrank_eq.symm.trans Module.finrank_baseChange).symm
end
end PhaseTwo.RootVector
