import CharTwo.BarScalarNatural
import CharTwo.BarScalarDescent

/-!
# Canonical base change of first-kernel cohomology

This isomorphism is defined by extending normalized cochains. It
holds for all finite-type affine groups in characteristic two. In
the smooth case it agrees with the existing adic isomorphism.
-/

namespace CharTwo
noncomputable section
open scoped TensorProduct
set_option autoImplicit false

namespace Scalar.Extends
variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S} (h : Extends K L i)

theorem grade_projection (M : Submodule K R) (N : Submodule L S)
    (f : Module.End K R) (g : Module.End L S) (hc : ∀ x, g (i x) = i (f x))
    (hf : ∀ x, f x ∈ M) (hg : ∀ y ∈ N, g y = y) (hi : ∀ x ∈ M, i x ∈ N) :
    (M.baseChange L).map h.equiv.toLinearMap = N := by
  rw [Submodule.baseChange_eq_span,Submodule.map_span,Submodule.map_coe,Set.image_image]
  have he : (fun a => h.equiv.toLinearMap ((TensorProduct.mk K L R 1) a)) = i :=
    funext h.equiv_one
  rw [he]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨a,ha,rfl⟩
    exact hi a ha
  intro y hy
  obtain ⟨s,hs⟩ := h.expand y
  rw [← hg y hy,← hs,map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul,hc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hf _,rfl⟩)

theorem tensor_square_apply {P Q : Type} [CommRing P] [Algebra K P] [CommRing Q] [Algebra L Q]
    {j : P →+* Q} (t : Extends K L j) (f : R →ₐ[K] P) (g : S →ₐ[L] Q)
    (hc : ∀ x, g (i x) = j (f x)) (z : L ⊗[K] R) :
    g (h.equiv z) = t.equiv (Algebra.TensorProduct.map (AlgHom.id L L) f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c a =>
    rw [h.equiv_tmul,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,t.equiv_tmul,map_smul,hc]

theorem equiv_uniq (e : L ⊗[K] R ≃ₐ[L] S)
    (he : ∀ a, e ((1:L) ⊗ₜ[K] a) = i a) : e = h.equiv := by
  apply AlgEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c a => rw [h.equiv_tmul,← smul_one,map_smul,he]

end Scalar.Extends

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [CharP K 2]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

attribute [local instance] finiteAug

theorem barChange_semilinear : (G.barChange L).Semilinear :=
  ⟨G.scalarAug_add L,G.scalarAug_smul L⟩

theorem scalarBarH_extends : Scalar.Extends K L (G.scalarBarH L) :=
  Scalar.Extends.recognize ((G.barChange L).cohomology_scalar)
    (G.barChange_semilinear L).cohomology_span
    (G.barChange_semilinear L).cohomology_independent

def extendBarH : L ⊗[K] G.H ≃ₐ[L] (G.extendField L).H := (G.scalarBarH_extends L).equiv

theorem extendBarH_tmul (c : L) (x : G.H) :
    G.extendBarH L (c ⊗ₜ[K] x) = c • G.scalarBarH L x :=
  (G.scalarBarH_extends L).equiv_tmul c x

theorem extendBarH_cls (c : L) (z : Bar.cycles K G.Aug) :
    G.extendBarH L (c ⊗ₜ[K] Bar.cls K G.Aug z) =
      c • Bar.cls L (G.extendField L).Aug (G.scalarBarCycles L z) := by
  rw [G.extendBarH_tmul,G.scalarBarH_cls]

theorem extendBarH_degree (q : ℕ) :
    ((G.Hq q).baseChange L).map (G.extendBarH L).toLinearMap = (G.extendField L).Hq q :=
  (G.scalarBarH_extends L).grade_projection _ _ (Bar.component K G.Aug q)
    (Bar.component L (G.extendField L).Aug q) (G.scalarBarH_component L q)
    (fun x => Bar.component_mem K G.Aug x q) (fun _ hx => Bar.component_same hx)
    (fun _ hx => G.scalarBarH_degree L hx)

theorem extendH_eq_bar (s : G.Smooth) : G.extendH L s = G.extendBarH L :=
  (G.scalarBarH_extends L).equiv_uniq _ fun a => by rw [G.extendH_one,G.scalarH_eq_bar]

theorem Hom.extendBarH_natural {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H) (x : L ⊗[K] H.H) :
    (f.scalarExtension L).pullH (H.extendBarH L x) =
      G.extendBarH L (Algebra.TensorProduct.map (AlgHom.id L L) f.pullH x) :=
  (H.scalarBarH_extends L).tensor_square_apply (G.scalarBarH_extends L) f.pullH
    (f.scalarExtension L).pullH (f.scalarBarH_natural L) x

end AffineGroup
end
end CharTwo
