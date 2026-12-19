import CharTwo.BarScalarGrading

/-!
# Naturality of scalar extension of the cup algebra

A homomorphism of affine group schemes gives compatible maps after
arbitrary extension of the ground field. The square is checked on
the coordinate ring of the first kernel, on distributions, and on
normalized cochains before passing to cohomology.
-/

namespace CharTwo.AffineGroup.Hom
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H)
    (L : Type) [Field L] [Algebra K L]

def scalarExtension : (G.extendField L).Hom (H.extendField L) :=
  ofComul (Algebra.TensorProduct.map (AlgHom.id L L) f.pull) <| by
    intro z
    induction z using TensorProduct.inductionOn with
    | add t u ht hu => simp only [map_add,ht,hu]
    | tmul c b =>
      rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul,
        Algebra.TensorProduct.map_tmul,AlgHom.id_apply,G.extendField_Δ,H.extendField_Δ,f.comul]
      generalize H.Δ b = t
      induction t using TensorProduct.inductionOn with
      | add t u ht hu => simp only [map_add,smul_add,ht,hu]
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul,Scalar.tensor_tmul,AlgHom.id_apply]

theorem scalarExtension_pull (c : L) (b : B) :
    (f.scalarExtension L).pull (c ⊗ₜ[K] b) = c ⊗ₜ[K] f.pull b :=
  Algebra.TensorProduct.map_tmul _ _ _ _

variable [CharP K 2] [CharP L 2]

theorem scalarFirst_natural (b : H.First) :
    (f.scalarExtension L).first.pull (H.scalarFirst L b) =
      G.scalarFirst L (f.first.pull b) := by
  obtain ⟨a,rfl⟩ := H.π_surjective b
  change (f.scalarExtension L).onFirst (H.scalarFirst L (H.π a)) =
    G.scalarFirst L (f.onFirst (H.π a))
  rw [H.scalarFirst_π,onFirst_π,onFirst_π,G.scalarFirst_π,Scalar.incl_apply,
    f.scalarExtension_pull,Scalar.incl_apply]

theorem scalarDist_natural (x : G.Dist) :
    (f.scalarExtension L).first.dual (G.scalarDist L x) =
      H.scalarDist L (f.first.dual x) := by
  apply H.scalarDist_ext L
  intro b
  rw [dual_lin,f.scalarFirst_natural,G.scalarDist_apply,H.scalarDist_apply,dual_lin]

theorem scalarAug_natural (x : G.Aug) :
    (f.scalarExtension L).augMap (G.scalarAug L x) =
      H.scalarAug L (f.augMap x) := Subtype.ext (f.scalarDist_natural L x.val)

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem scalarBar_natural (x : Bar.Cochain K H.Aug) :
    Bar.cochainMap (f.scalarExtension L).augMap (H.scalarBar L x) =
      G.scalarBar L (Bar.cochainMap f.augMap x) := by
  apply G.scalarBar_unique
  intro l
  rw [Bar.cochainMap_apply,Bar.cochainMap_apply,← H.scalarBar_apply L x,List.map_map,List.map_map]
  rw [show (f.scalarExtension L).augMap ∘ G.scalarAug L = H.scalarAug L ∘ f.augMap
    from funext (f.scalarAug_natural L)]

theorem scalarBarH_natural (x : H.H) :
    (f.scalarExtension L).pullH (H.scalarBarH L x) = G.scalarBarH L (f.pullH x) := by
  obtain ⟨z,rfl⟩ := Bar.cls_surjective K H.Aug x
  exact congrArg (Bar.cls L (G.extendField L).Aug) (Subtype.ext (f.scalarBar_natural L z.val))

theorem scalarH_natural (s : G.Smooth) (t : H.Smooth) (x : H.H) :
    (f.scalarExtension L).pullH (H.scalarH L t x) = G.scalarH L s (f.pullH x) := by
  rw [H.scalarH_eq_bar,G.scalarH_eq_bar,f.scalarBarH_natural]

omit [CharP K 2] [CharP L 2] in
private theorem natural_tensor {R S R' S' : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [CommRing R'] [CommRing S'] [Algebra L R'] [Algebra L S']
    (r : L ⊗[K] R ≃ₐ[L] R') (t : L ⊗[K] S ≃ₐ[L] S') (p : R →ₐ[K] S) (p' : R' →ₐ[L] S')
    (h : ∀ a, p' (r ((1:L) ⊗ₜ[K] a)) = t ((1:L) ⊗ₜ[K] p a)) (x : L ⊗[K] R) :
    p' (r x) = t (Algebra.TensorProduct.map (AlgHom.id L L) p x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,← Scalar.smul_one L c x,
      ← Scalar.smul_one L c (p x),map_smul,map_smul,map_smul,h]

theorem extendH_natural (s : G.Smooth) (t : H.Smooth) (x : L ⊗[K] H.H) :
    (f.scalarExtension L).pullH (H.extendH L t x) =
      G.extendH L s (Algebra.TensorProduct.map (AlgHom.id L L) f.pullH x) := by
  refine natural_tensor L (H.extendH L t) (G.extendH L s) f.pullH
    (f.scalarExtension L).pullH ?_ x
  intro a
  rw [H.extendH_one,G.extendH_one,f.scalarH_natural L s t]

end
end CharTwo.AffineGroup.Hom
