import CharTwo.SymbolBorelDensity
import Mathlib.LinearAlgebra.Determinant
import CharTwo.VertexUnipotent

/-!
# Regular minors on a dense cell

Let S be finite dimensional and disjoint from T. A translate of a
dense cell contains some g for which no nonzero vector of S is sent
into T. The test function is the determinant on S obtained by
projecting along a complement containing T.
-/
namespace CharTwo.AffineGroup.Flag
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [AddCommGroup M] [Module K M] {F : G.Flag} {π : Action K (G.Point K) M}
  {S T : Submodule K M}

theorem projection_of_disjoint (hst : Disjoint S T) :
    ∃ P : M →ₗ[K] S, (∀ x : S, P x.val = x) ∧ ∀ x ∈ T, P x = 0 := by
  let q := T.mkQ.comp S.subtype
  have hq : q.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hst x.val x.property
      ((Submodule.Quotient.mk_eq_zero T).mp hx))
  obtain ⟨f,hf⟩ := q.exists_leftInverse_of_injective hq
  refine ⟨f.comp T.mkQ,fun x => LinearMap.congr_fun hf x,fun x hx => ?_⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero T).mpr hx,map_zero]

theorem RegularCoefficients.minor (reg : RegularCoefficients π) [Module.Finite K S]
    (P : M →ₗ[K] S) :
    ∃ a : A, ∀ g : G.Point K, g.eval a = LinearMap.det ((P.comp (π g)).comp S.subtype) := by
  let b := Module.finBasis K S
  choose c hc using fun i j => reg ((b.coord i).comp P) (b j).val
  let N : Matrix _ _ A := Matrix.of c
  refine ⟨N.det,fun g => ?_⟩
  rw [AlgHom.map_det,← LinearMap.det_toMatrix b]
  congr 1
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply]
  exact hc i j g

theorem DenseProduct.minor (hd : F.DenseProduct)
    (reg : RegularCoefficients π) [Module.Finite K S] (hst : Disjoint S T)
    (z : G.Point K) :
    ∃ u ∈ F.U, ∃ t ∈ F.T.τ.range, ∃ v ∈ F.Uminus,
      ∀ x ∈ S, π (z⁻¹*(u*t*v)) x ∈ T → x = 0 := by
  obtain ⟨P,hp,ht⟩ := projection_of_disjoint hst
  obtain ⟨a,ha⟩ := reg.minor (P.comp (π z⁻¹))
  by_contra! he
  have hz : a = 0 := by
    apply hd
    intro u hu t ht' v hv
    obtain ⟨x,hx,hm,hn⟩ := he u hu t ht' v hv
    rw [ha,LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hk
    apply hn
    apply congrArg Subtype.val (show (⟨x,hx⟩ : S) = 0 from ?_)
    apply LinearMap.ker_eq_bot'.mp hk
    rw [map_mul,mul_apply_eq_comp] at hm
    exact ht _ hm
  have h₀ : ((P.comp (π z⁻¹)).comp (π z)).comp S.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change P (π z⁻¹ (π z x.val)) = x
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,hp]
  have he' := ha z
  rw [h₀,LinearMap.det_id,hz,map_zero] at he'
  exact zero_ne_one he'

end
end CharTwo.AffineGroup.Flag
