import CharTwo.VertexDualityFamily
import CharTwo.VertexGradedLift

/-!
# Lifting a graded action through a polynomial presentation

The parameter variables need not form a stable subspace. Subtract the
linear lift of each parameter from its variable and fix this difference.
On the remaining variables act by the given homogeneous representations.
-/
namespace CharTwo.Canonical.Ambient.Family
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R J σ : Type} [Field K] [CommRing R] [Algebra K R]
    {W : IndexedAlgebra K R ℤ} {ι : J → Type} {a : J → ℕ}
    (b : ∀ j, Module.Basis (ι j) K (W.space (a j)))
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} {Y : G.AlgebraAction R}
    (h : Graded W Y) (o : J) (r : σ → W.space (a o)) (g : G.Point K)

theorem scalar_one (j : J) (x : W.space (a j)) : h.scalar 1 _ x = x := by
  apply Subtype.ext
  change Y.act 1 x.val = _
  rw [Y.act_one]
  rfl

theorem scalar_mul (k : G.Point K) (j : J) (x : W.space (a j)) :
    h.scalar (g*k) _ x = h.scalar g _ (h.scalar k _ x) :=
  Subtype.ext (DFunLike.congr_fun (Y.act_mul g k) x.val)

def difference (s : σ) : PolyRing K σ (Sigma ι) :=
  C (X s) - lift b σ o (r s)

def subst : PolyRing K σ (Sigma ι) →ₐ[K] PolyRing K σ (Sigma ι) :=
  substitute K
    (fun i : Sigma ι => lift b σ i.1 (h.scalar g _ (b i.1 i.2)))
    (fun s => difference b o r s + lift b σ o (h.scalar g _ (r s)))

theorem subst_X (i : Sigma ι) :
    subst b h o r g (X i) = lift b σ i.1 (h.scalar g _ (b i.1 i.2)) :=
  substitute_X _ _ _

theorem subst_CX (s : σ) :
    subst b h o r g (C (X s)) = difference b o r s + lift b σ o (h.scalar g _ (r s)) :=
  substitute_CX _ _ _

theorem subst_lift (j : J) (x : W.space (a j)) :
    subst b h o r g (lift b σ j x) = lift b σ j (h.scalar g _ x) := by
  have he : (subst b h o r g).toLinearMap.comp (lift b σ j) =
      (lift b σ j).comp (h.scalar g _) := by
    apply (b j).ext
    intro k
    change subst b h o r g (lift b σ j (b j k)) = _
    rw [lift_basis,subst_X]
    rfl
  exact LinearMap.congr_fun he x

theorem subst_difference (s : σ) :
    subst b h o r g (difference b o r s) = difference b o r s := by
  conv_lhs => rw [difference,map_sub,subst_CX,subst_lift,add_sub_cancel_right]

def pointAction : G.Point K →* (PolyRing K σ (Sigma ι) →ₐ[K] PolyRing K σ (Sigma ι)) where
  toFun := subst b h o r
  map_one' := by
    apply variable_ext
    · intro i
      rw [subst_X,scalar_one h i.1,lift_basis]
      rfl
    intro s
    rw [subst_CX,scalar_one h o,difference,sub_add_cancel]
    rfl
  map_mul' g k := by
    apply variable_ext
    · intro i
      rw [AlgHom.mul_apply,subst_X,subst_X,subst_lift,scalar_mul h g k i.1]
    intro s
    rw [AlgHom.mul_apply,subst_CX,subst_CX,map_add,subst_difference,
      subst_lift,scalar_mul h g k o]

theorem intertwines (p : PolyRing K σ (Sigma ι)) :
    present K (fun s => (r s).val) (input b) (pointAction b h o r g p) =
      Y.act g (present K (fun s => (r s).val) (input b) p) := by
  let f := present K (fun s => (r s).val) (input b)
  have he : f.comp (subst b h o r g) = (Y.act g).comp f := by
    apply variable_ext
    · intro i
      rw [AlgHom.comp_apply,AlgHom.comp_apply,subst_X]
      unfold f
      rw [present_lift,present_X]
      rfl
    intro s
    rw [AlgHom.comp_apply,AlgHom.comp_apply,subst_CX,difference,map_add,map_sub]
    unfold f
    rw [present_lift,present_lift,present_C,aeval_X,sub_self,zero_add]
    rfl
  exact DFunLike.congr_fun he p

end
end CharTwo.Canonical.Ambient.Family
