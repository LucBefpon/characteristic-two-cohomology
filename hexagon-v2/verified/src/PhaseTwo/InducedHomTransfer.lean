import PhaseTwo.GroundFiltrationSize

/-! # Transport of intertwiners under Frobenius-semilinear identifications -/
namespace PhaseTwo.InducedHom
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundFiltration
variable {K A M N P Q : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q]
    {V : G.frobeniusTwist.Representation M} {W : G.frobeniusTwist.Representation N}
    {U : (G.extendField L).Representation P} {Z : (G.extendField L).Representation Q}
    (p : Form V U) (q : Form W Z)

def transport (T : M →ₗ[K] N) : P →ₗ[L] Q where
  toFun x := q.e.symm (T.baseChange L (p.e x))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' c x := by rw [p.smul,map_smul,q.smul_symm]; rfl

theorem transport_act (T : M →ₗ[K] N) (hT : V.Intertwines W T)
    (g : (G.extendField L).Point L) (x : P) :
    transport p q T (U.onPoints g x) = Z.onPoints g (transport p q T x) := by
  apply q.e.injective
  rw [q.act]
  change q.e (q.e.symm (T.baseChange L (p.e (U.onPoints g x)))) =
    W.onTest L _ (q.e (q.e.symm (T.baseChange L (p.e x))))
  rw [q.e.apply_symm_apply,q.e.apply_symm_apply,p.act,
    (Representation.intertwines_test V W T).mp hT]

theorem transport_zero {T : M →ₗ[K] N} (h : transport p q T = 0) : T = 0 := by
  have hh (x : L ⊗[K] M) : T.baseChange L x = 0 := by
    obtain ⟨x,rfl⟩ := p.e.surjective x
    apply q.e.symm.injective
    change transport p q T x = q.e.symm 0
    rw [h,map_zero]
    rfl
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  apply LinearMap.ext
  intro x
  have he := congrArg (slice u) (hh ((1:L) ⊗ₜ[K] x))
  rw [LinearMap.baseChange_tmul,slice_tmul,hu,one_smul,map_zero] at he
  exact he

theorem transport_scalar {T : M →ₗ[K] M} {c : L} (h : transport p p T = c • LinearMap.id) :
    ∃ b : K, T = b • LinearMap.id := by
  have hh (x : L ⊗[K] M) : T.baseChange L x = c^2 • x := by
    obtain ⟨x,rfl⟩ := p.e.surjective x
    apply p.e.symm.injective
    change transport p p T x = p.e.symm (c^2 • p.e x)
    rw [h,p.smul_symm,p.e.symm_apply_apply]
    rfl
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  refine ⟨u (c^2),LinearMap.ext fun x => ?_⟩
  have he := congrArg (slice u) (hh ((1:L) ⊗ₜ[K] x))
  rw [LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
    slice_tmul,slice_tmul,hu,one_smul] at he
  exact he

end
end PhaseTwo.InducedHom
