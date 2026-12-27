import EvePairFlat

/-!
# Flatness for the actual tensor coordinates

Use the released Cartesian and module-flatness tests. This identifies the
base change in the required order of tensor factors, for any extra algebra.
-/
namespace EvePair
open CharTwo.AffineGroup CharTwo.OrbitOpen Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

private theorem flat_retract (h : Flat R T) (f : S →ₗ[R] T) (g : T →ₗ[R] S)
    (e : ∀ s, g (f s) = s) : Flat R S := by
  intro M N _ _ _ _ l hl x y he
  have nat (z : S ⊗[R] M) : l.lTensor T (f.rTensor M z) = f.rTensor N (l.lTensor S z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]
    | tmul s m => rw [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]
  have left (z : S ⊗[R] M) : g.rTensor M (f.rTensor M z) = z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | tmul s m => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,e]
  have hxy : f.rTensor M x = f.rTensor M y := h l hl (by rw [nat,nat,he])
  exact (left x).symm.trans ((congrArg (g.rTensor M) hxy).trans (left y))

end

variable {K R A S T : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

/-- Transport the existing flatness of the standard tensor base change
across the two maps given by the pullback properties. -/
theorem flat_cartesian {j : R →ₐ[K] A} {p : R →ₐ[K] S} {u : S →ₐ[K] T} {v : A →ₐ[K] T}
    (hj : FlatMap j) (c : Cartesian j p u v) : FlatMap u := by
  let := j.toAlgebra
  let := p.toAlgebra
  let := u.toAlgebra
  let : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun k => (j.commutes k).symm
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (p.commutes k).symm
  have t := cartesian_of_tensor j p
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := c.lift _ _ t.square
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := t.lift _ _ c.square
  have e : g.comp f = AlgHom.id K T := by
    apply (c.lift u v c.square).unique _ ⟨rfl,rfl⟩
    exact ⟨by rw [AlgHom.comp_assoc,hf,hg],by rw [AlgHom.comp_assoc,hf',hg']⟩
  let F : T →ₐ[S] S ⊗[R] A := { f.toRingHom with commutes' := DFunLike.congr_fun hf }
  let H : S ⊗[R] A →ₐ[S] T := { g.toRingHom with commutes' := DFunLike.congr_fun hg }
  change Flat S T
  exact flat_retract (R := S) (S := T) (T := S ⊗[R] A) (Flat.baseChange R S A hj)
    F.toLinearMap H.toLinearMap
    (DFunLike.congr_fun e)

/-- The coordinate square for extending j by the identity on the second
factor has the universal property of the affine fibre product. -/
theorem tensor_cartesian (j : R →ₐ[K] A) (S : Type) [CommRing S] [Algebra K S] :
    Cartesian j (includeLeft : R →ₐ[K] R ⊗[K] S)
      (Algebra.TensorProduct.map j (AlgHom.id K S)) includeLeft := by
  let u := Algebra.TensorProduct.map j (AlgHom.id K S)
  have left : u.comp (includeLeft (S := K)) = (includeLeft (S := K)).comp j :=
    map_comp_includeLeft _ _
  have right : u.comp includeRight = includeRight := by
    unfold u
    rw [map_comp_includeRight,AlgHom.comp_id]
  refine ⟨left,?_⟩
  intro W _ _ l r hl
  let f := productMap r (l.comp includeRight)
  have a : f.comp (includeLeft (S := K)) = r := AlgHom.ext (product_left _ _)
  have b : f.comp includeRight = l.comp includeRight := AlgHom.ext (product_right _ _)
  refine ⟨f,⟨?_,a⟩,?_⟩
  · change f.comp u = l
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc,left,←AlgHom.comp_assoc,a,hl]
    change (f.comp u).comp includeRight = l.comp includeRight
    rw [AlgHom.comp_assoc,right,b]
  rintro g ⟨h,k⟩
  change g.comp u = l at h
  apply Algebra.TensorProduct.ext (k.trans a.symm)
  change g.comp includeRight = f.comp includeRight
  rw [b,←h,AlgHom.comp_assoc,right]

theorem flat_tensor {j : R →ₐ[K] A} (hj : FlatMap j) (S : Type) [CommRing S] [Algebra K S] :
    FlatMap (Algebra.TensorProduct.map j (AlgHom.id K S)) :=
  flat_cartesian hj (tensor_cartesian j S)

#print axioms flat_cartesian
#print axioms tensor_cartesian
#print axioms flat_tensor

end
end EvePair
