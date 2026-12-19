import CharTwo.VertexDualityDifferentials

/-!
# The polynomial module of top forms

Both universal properties are literal. The free module on the
differentials represents derivations, and the determinant represents
alternating maps from this module in top degree.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι]

variable {M : Type} [AddCommGroup M] [Module (PolyRing K σ ι) M]

theorem exteriorD_universal [Module K M] [IsScalarTower K (PolyRing K σ ι) M]
    (δ : Derivation K (PolyRing K σ ι) M) :
    ∃! f : Forms K σ ι →ₗ[PolyRing K σ ι] M, ∀ p, f (exteriorD K σ ι p) = δ p := by
  let b := dBasis K σ ι
  let f := b.constr (PolyRing K σ ι) (fun i => δ (vars K σ ι i))
  have h (i : ι ⊕ σ) : f (exteriorD K σ ι (vars K σ ι i)) = δ (vars K σ ι i) := by
    rw [exteriorD_vars]
    exact Module.Basis.constr_basis b _ _ _
  refine ⟨f,fun p => ?_,fun k hk => b.ext (fun i => ?_)⟩
  · obtain ⟨q,rfl⟩ := (flatten K σ ι).surjective p
    induction q using MvPolynomial.induction_on with
    | C c =>
      change f (exteriorD K σ ι (flatten K σ ι (algebraMap K _ c))) = _
      rw [AlgEquiv.commutes,Derivation.map_algebraMap,map_zero]
      change _ = δ (flatten K σ ι (algebraMap K _ c))
      rw [AlgEquiv.commutes,Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      have hi : f (exteriorD K σ ι (flatten K σ ι (X i))) = δ (flatten K σ ι (X i)) := h i
      rw [map_mul,Derivation.leibniz,map_add,map_smul,map_smul,hp,hi,Derivation.leibniz]
  change k (dBasis K σ ι i) = f (dBasis K σ ι i)
  rw [←exteriorD_vars,hk,h]

variable [DecidableEq σ] [DecidableEq ι]

def wedge (K σ ι : Type) [Field K] [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι] :
    Forms K σ ι [⋀^ (ι ⊕ σ)]→ₗ[PolyRing K σ ι] PolyRing K σ ι :=
  Module.Basis.det (R := PolyRing K σ ι) (M := Forms K σ ι) (dBasis K σ ι)

theorem wedge_basis :
    wedge K σ ι (fun i => exteriorD K σ ι (vars K σ ι i)) = 1 := by
  rw [show (fun i => exteriorD K σ ι (vars K σ ι i)) = ⇑(dBasis K σ ι) from
    funext exteriorD_vars,wedge,Module.Basis.det_self]

theorem wedge_universal (f : Forms K σ ι [⋀^ (ι ⊕ σ)]→ₗ[PolyRing K σ ι] M) :
    ∃! l : PolyRing K σ ι →ₗ[PolyRing K σ ι] M, l.compAlternatingMap (wedge K σ ι) = f := by
  let b := dBasis K σ ι
  let l := LinearMap.toSpanSingleton (PolyRing K σ ι) M (f b)
  have he : l.compAlternatingMap (wedge K σ ι) = f := by
    apply b.ext_alternating
    intro v hv
    let e := Equiv.ofBijective v ⟨hv,Finite.surjective_of_injective hv⟩
    change (l.compAlternatingMap (wedge K σ ι)) (b ∘ e) = f (b ∘ e)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm,LinearMap.compAlternatingMap_apply]
    change Equiv.Perm.sign e • l (b.det b) = _
    rw [Module.Basis.det_self]
    change Equiv.Perm.sign e • ((1 : PolyRing K σ ι) • f b) = _
    rw [one_smul]
  refine ⟨l,he,fun k hk => LinearMap.ext (fun p => ?_)⟩
  have eq := DFunLike.congr_fun (hk.trans he.symm) (⇑b)
  change k (b.det b) = l (b.det b) at eq
  rw [Module.Basis.det_self] at eq
  have hm : p • (1 : PolyRing K σ ι) = p := mul_one _
  rw [← hm,map_smul,map_smul,eq]

end
end CharTwo.Canonical.Ambient
