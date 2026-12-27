import CharTwo.SymbolParityAdjoint
import CharTwo.SymbolParityPiece
import CharTwo.SymbolPGLStandard
import CharTwo.SymbolPGLCenter
import CharTwo.SymbolPGLWeights
import CharTwo.SymbolSLRoots

/-! # The parity homomorphism on both central forms of type A₁ -/
noncomputable section
namespace CharTwo.PGL2
set_option autoImplicit false
open AffineGroup
open scoped TensorProduct
variable {K R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing R] [Algebra K R]

omit [CharP K 2] [IsAlgClosed K] in
private theorem scalar_inj {M : Type} [AddCommGroup M] [Module K M]
    {x : M} (hx : x ≠ 0) {s t : R} (h : s ⊗ₜ[K] x = t ⊗ₜ[K] x) : s = t := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hx
  have e := congrArg (fun y => TensorProduct.rid K R (f.lTensor R y)) h
  simpa only [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,hf,one_smul] using e

set_option maxHeartbeats 800000 in
/-- The central character on the degree-one self-Ext module identifies the
scheme homomorphism ζ with the scalar embedding, even at infinitesimal points. -/
theorem sl_zeta {F : (S K).Flag} (d : F.Data) (z : rootsOfUnity 2 R)
    (i j : Fin 2) : SL2.points K R (d.zeta R z) i j = (z.val : R) * (1 : SL2.Mat R) i j := by
  have hk : (projection K).point (d.zeta R z) = 1 := by
    change d.zeta R z ∈ ((projection K).point (R := R)).ker
    rw [kernel_center]
    exact d.zeta_central (SL2.reductive K) z
  obtain ⟨t,⟨_,ht⟩,_⟩ := (kernel K _).mp hk
  have h := (standard_matrix K (d.zeta R z) 0).symm.trans
    (d.zeta_ext_tmul (SL2.reductive K) 1 z (standard_degree K 0))
  have h0 : standard K 0 ≠ 0 := by
    intro he
    apply (index_one_nonfixed K 1).2
    change standard K 0 ∈ _
    rw [he]
    exact Subalgebra.zero_mem _
  rw [Fin.sum_univ_two,ht,ht,show (1 : SL2.Mat R) 0 0 = 1 from rfl,
    show (1 : SL2.Mat R) 1 0 = 0 from rfl,mul_one,mul_zero,
    TensorProduct.zero_tmul,add_zero,pow_one] at h
  rw [ht,scalar_inj h0 h]

theorem sl_zeta_sign_ne {F : (S K).Flag} (d : F.Data) :
    d.zeta (Symbol.Jets.Trunc K 2) (Flag.Data.Parity.sign K) ≠ 1 := by
  intro ht
  have hh := d.zeta_sign_iff.mp ht (SL2.ω d)
  rw [SL2.height,SL2.degree_ω,Int.even_iff] at hh
  exact absurd hh (by decide)

theorem pgl_zeta {F : (group K).Flag} (d : F.Data) (z : rootsOfUnity 2 R) : d.zeta R z = 1 := by
  apply d.zeta_trivial _ z
  intro a
  obtain ⟨n,rfl⟩ := primitive d a
  rw [height,Flag.Data.degree,Lattice.smul_pair,show Lattice.pair (α d) d.η = 2 from degree_α d]
  exact ⟨n,by ring⟩

end CharTwo.PGL2
