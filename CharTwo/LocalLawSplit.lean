import CharTwo.LocalLawAction
import CharTwo.LocalToralVariable

/-!
# Coordinates adapted to a linear splitting

For the projection of a restricted vector space to a quotient, any
linear section supplies coordinates over the cochain ring of the quotient.
The linear section need not preserve the restricted square.
-/

namespace CharTwo.Local
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {K W U V I J L : Type} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J] [Fintype L]

namespace Coordinates
variable (B : Module.Basis I K W) (B' : Module.Basis J K W)

def change : Q J K →ₐ[K] Q I K :=
  aeval fun j => ∑ i, X i * C (B'.repr (B i) j)

omit [Fintype J] in
theorem change_X (j : J) :
    change B B' (X j) = ∑ i, X i * C (B'.repr (B i) j) := aeval_X _ _

omit [Fintype J] in
theorem change_hom (j : J) : (change B B' (X j)).IsHomogeneous 1 := by
  rw [change_X]
  apply IsHomogeneous.sum
  exact fun _ _ => (isHomogeneous_X _ _).mul (isHomogeneous_C _ _)

omit [Fintype J] in
theorem change_eval (w : W) : (aeval (B.repr w)).comp (change B B') = aeval (B'.repr w) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,change_X,aeval_X]
  simpa only [map_sum,map_mul,aeval_X,aeval_C,show ∀ a : K, algebraMap K K a = a from fun _ => rfl,map_smul,smul_eq_mul,Module.Basis.coord_apply]
    using congrArg (B'.coord j) (B.sum_repr w)

theorem change_cancel : (change B B').comp (change B' B) = AlgHom.id K (Q I K) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,AlgHom.id_apply]
  apply small_degree_ext (by decide : 1 ≤ 2)
    (map_homogeneous _ (change_hom B B') (change_hom B' B i)) (isHomogeneous_X _ _)
  intro y
  obtain ⟨w,rfl⟩ := B.equivFun.surjective y
  change aeval (B.repr w) _ = aeval (B.repr w) _
  rw [← AlgHom.comp_apply,change_eval,← AlgHom.comp_apply,change_eval]

def equiv : Q J K ≃ₐ[K] Q I K :=
  AlgEquiv.ofAlgHom _ _ (change_cancel B B') (change_cancel B' B)

theorem equiv_X (j : J) :
    equiv B B' (X j) = ∑ i, X i * C (B'.repr (B i) j) := change_X _ _ _

end Coordinates

namespace Law
variable (P : Law K W I) (S : Law K U J)
    (B : Module.Basis L K V) (e : (V × U) ≃ₗ[K] W)

def fst (e : (V × U) ≃ₗ[K] W) : W →ₗ[K] V := (LinearMap.fst K V U).comp e.symm.toLinearMap
def snd (e : (V × U) ≃ₗ[K] W) : W →ₗ[K] U := (LinearMap.snd K V U).comp e.symm.toLinearMap
def sec (e : (V × U) ≃ₗ[K] W) : U →ₗ[K] W := e.toLinearMap.comp (LinearMap.inr K V U)

theorem fst_apply (v : V) (u : U) : fst e (e (v,u)) = v := by
  change (e.symm (e (v,u))).1 = v
  rw [LinearEquiv.symm_apply_apply]

theorem snd_apply (v : V) (u : U) : snd e (e (v,u)) = u := by
  change (e.symm (e (v,u))).2 = u
  rw [LinearEquiv.symm_apply_apply]

theorem sec_apply (u : U) : sec e u = e (0,u) := rfl

def splitting : MvPolynomial L (Q J K) ≃ₐ[K] Q I K :=
  (sumAlgEquiv K L J).symm.trans (Coordinates.equiv P.basis ((B.prod S.basis).map e))

theorem splitting_X (i : L) :
    P.splitting S B e (X i) = P.linear ((B.coord i).comp (fst e)) := by
  rw [splitting,AlgEquiv.trans_apply,sumAlgEquiv_symm_X,Coordinates.equiv_X,linear]
  apply Finset.sum_congr rfl
  intro j _
  rw [Module.Basis.map_repr,LinearEquiv.trans_apply,Module.Basis.prod_repr_inl,
    LinearMap.comp_apply,Module.Basis.coord_apply]
  rfl

theorem splitting_C (q : Q J K) : P.splitting S B e (C q) = P.pull S (snd e) q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [C_eq_algebraMap,C_eq_algebraMap,← IsScalarTower.algebraMap_apply K (Q J K),AlgEquiv.commutes,
      AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | mul_X x j hx =>
    rw [map_mul,map_mul,map_mul,hx,pull_X]
    congr 1
    rw [splitting,AlgEquiv.trans_apply,sumAlgEquiv_symm_C_X,Coordinates.equiv_X,linear]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.Basis.map_repr,LinearEquiv.trans_apply,Module.Basis.prod_repr_inr,
      LinearMap.comp_apply,Module.Basis.coord_apply]
    rfl

variable (e' : (K × U) ≃ₗ[K] W)

def lineEquiv : _root_.Polynomial (Q J K) ≃ₐ[K] Q I K :=
  ((uniqueAlgEquiv (Q J K) Unit).symm.restrictScalars K).trans
    (P.splitting S (Module.Basis.singleton Unit K) e')

theorem lineEquiv_C (q : Q J K) :
    P.lineEquiv S e' (_root_.Polynomial.C q) = P.pull S (snd e') q := by
  rw [lineEquiv,AlgEquiv.trans_apply,AlgEquiv.restrictScalars_apply,uniqueAlgEquiv_symm_apply,
    _root_.Polynomial.eval₂_C,splitting_C]

theorem lineEquiv_X : P.lineEquiv S e' _root_.Polynomial.X = P.linear (fst e') := by
  rw [lineEquiv,AlgEquiv.trans_apply,AlgEquiv.restrictScalars_apply,uniqueAlgEquiv_symm_apply,
    _root_.Polynomial.eval₂_X,splitting_X]
  apply congrArg P.linear
  ext x
  rw [LinearMap.comp_apply,Module.Basis.coord_apply,Module.Basis.singleton_repr]

end Law
end
end CharTwo.Local
