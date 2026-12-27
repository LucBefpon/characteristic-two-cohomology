import PhaseTwo.ManuscriptDegreesLinear

/-! # The restricted Lie involution intertwines the torus with inversion -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Opposition
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra
open CharTwo.Extension.WeylInvolutions hiding rootVec rootVec_of_pos rootVec_of_neg
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights
open PhaseTwo.Manuscript.Parabolic

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.G2SL4
variable (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble) (hu : Coherent p)
include hd hu

theorem map_basis_ad (i j : SubIndex F d.signedRoots) :
    changeSign hp ht (G.model.ad (basis hp ht i) (basis hp ht j)) =
      G.model.ad (changeSign hp ht (basis hp ht i)) (changeSign hp ht (basis hp ht j)) := by
  rw [basis_eq,basis_eq]
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [subFrame,subFrame,on_toral,on_toral,toralVec_ad_toralVec,map_zero]
    | inr b => exact toral_bracket hp ht i b.property
  | inr a =>
    cases j with
    | inl j =>
      rw [G.model.ad_symm, G.model.ad_symm (changeSign hp ht _)]
      exact toral_bracket hp ht j a.property
    | inr b => exact bracket hp ht hd hu a.property b.property

theorem map_ad (x y : G.lie) :
    changeSign hp ht (G.model.ad x y) =
      G.model.ad (changeSign hp ht x) (changeSign hp ht y) := by
  have H (i : SubIndex F d.signedRoots) :
      (changeSign hp ht).comp (G.model.ad (basis hp ht i)) =
        (G.model.ad (changeSign hp ht (basis hp ht i))).comp (changeSign hp ht) :=
    (basis hp ht).ext fun j => map_basis_ad hp ht hd hu i j
  have h : (changeSign hp ht).comp (G.model.ad x) =
      (G.model.ad (changeSign hp ht x)).comp (changeSign hp ht) := by
    apply (basis hp ht).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,G.model.ad_symm,G.model.ad_symm (changeSign hp ht x)]
    exact DFunLike.congr_fun (H i) x
  exact DFunLike.congr_fun h y

theorem map_bracket (x y : G.lie) :
    changeSign hp ht ((restrictedLieOfGroup G).bracket x y) =
      (restrictedLieOfGroup G).bracket (changeSign hp ht x) (changeSign hp ht y) := by
  have he (z w : G.lie) : (restrictedLieOfGroup G).bracket z w = G.model.ad z w :=
    Subtype.ext (G.model_ad z w).symm
  rw [he,he,map_ad hp ht hd hu]

theorem map_square (x : G.lie) :
    changeSign hp ht ((restrictedLieOfGroup G).rsq x) =
      (restrictedLieOfGroup G).rsq (changeSign hp ht x) := by
  have hx : x ∈ subLie p (Finset.Subset.refl d.signedRoots) := by
    rw [subLie_signedRoots_eq_top p hp ht]
    trivial
  unfold subLie at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    cases i with
    | inl i => rw [subFrame,restrictedLieOfGroup_rsq,toralVec_rsq,on_toral,restrictedLieOfGroup_rsq,toralVec_rsq]
    | inr a =>
      rw [subFrame,restrictedLieOfGroup_rsq,rootVec_rsq p hp,map_zero,on_root,restrictedLieOfGroup_rsq,rootVec_rsq p hp]
  | zero => rw [map_zero,RestrictedLie.rsq_zero,map_zero]
  | add y z _ _ h k =>
    rw [RestrictedLie.rsq_add,map_add,map_add,h,k,map_bracket hp ht hd hu,map_add,RestrictedLie.rsq_add]
  | smul c z _ h =>
    rw [RestrictedLie.rsq_smul,map_smul,h,map_smul,RestrictedLie.rsq_smul]

def equiv : RestrictedLie.Equiv (restrictedLieOfGroup G) (restrictedLieOfGroup G) where
  toLinearEquiv := { changeSign hp ht with
    invFun := changeSign hp ht
    left_inv := squares_to_id hp ht
    right_inv := squares_to_id hp ht }
  map_bracket' := map_bracket hp ht hd hu
  map_rsq' := map_square hp ht hd hu

omit hd hu in
theorem anti_torus (t : TorusPoints K F.rank) (x : G.lie) :
    changeSign hp ht (localAd (F.T.τ t) x) = localAd (F.T.τ (t⁻¹)) (changeSign hp ht x) := by
  have hh : (changeSign hp ht).comp (localAd (F.T.τ t)) =
      (localAd (F.T.τ (t⁻¹))).comp (changeSign hp ht) := by
    apply (basis hp ht).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,basis_eq]
    cases i with
    | inl j =>
      rw [subFrame,toralVec_weight F j t,map_smul,on_toral,toralVec_weight F j (t⁻¹),
        character_zero,character_zero]
    | inr a =>
      rw [subFrame,rootVec_weight p _ t,map_smul,on_root,rootVec_weight p _ (t⁻¹),
        neg_neg,character_neg,character_inv]
  exact DFunLike.congr_fun hh x


end Opposition

end
end PhaseTwo.ManuscriptDegrees
