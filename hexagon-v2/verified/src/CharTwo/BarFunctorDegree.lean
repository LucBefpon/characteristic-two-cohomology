import CharTwo.BarFunctorAction
import CharTwo.BarFunctorCoordinates

/-!
# The filtration and both gradings in independently selected coordinates

The extension on each associated graded piece is obtained by extending
the homogeneous projection. This argument applies to any affine group
over a field.
-/

namespace CharTwo.BarFunctor
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Symbol

variable {K A D : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} (L : Type) [Field L] [Algebra K L]
    [CommRing D] [Algebra L D] {X : AffineGroup L D}
    (i : X.Isomorphism (G.extendField L))

theorem extendGrT_degree (G : AffineGroup K A) (q : ℕ) :
    ((grade K G.F q).baseChange L).map (G.extendGrT L).toLinearMap =
      grade L (G.extendField L).F q := by
  have one (x : G.GrT) : G.extendGrT L ((1:L) ⊗ₜ[K] x) = G.scalarGrT L x :=
    (G.scalarGrT_extends L).equiv_one x
  rw [Submodule.baseChange_eq_span]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change G.extendGrT L ((1:L) ⊗ₜ[K] x) ∈ grade L _ _
    rw [one]
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_, Scalar.graded_proj _ (G.scalarT_F L) q y⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (G.extendGrT L).surjective y
    change projectionLinear L (G.extendField L).F q (G.extendGrT L z) ∈ _
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add]
      exact Submodule.add_mem _ hx hy
    | tmul c x =>
      rw [← Scalar.smul_one,map_smul,map_smul]
      apply Submodule.smul_mem
      refine ⟨(1:L) ⊗ₜ[K] proj G.F q x,Submodule.subset_span ⟨_,⟨x,rfl⟩,rfl⟩,?_⟩
      change G.extendGrT L _ = _
      rw [one,one]
      exact (Scalar.graded_proj _ (G.scalarT_F L) q x).symm

def tate : L ⊗[K] G.T ≃ₐ[L] X.T := (G.extendT L).trans i.tate

def graded : L ⊗[K] G.GrT ≃ₐ[L] X.GrT := (G.extendGrT L).trans i.graded

theorem filtered (q : ℤ) :
    (G.orderAt q).map (i.tate.toAlgHom.toRingHom.comp (G.scalarT L)) = X.orderAt q := by
  have ht : (G.orderAt q).map (G.scalarT L) = (G.extendField L).orderAt q := G.scalarT_F L q.toNat
  rw [← Ideal.map_map,ht]
  apply Ideal.ext
  intro x
  rw [Ideal.mem_map_iff_of_surjective i.tate.toAlgHom.toRingHom i.tate.surjective]
  obtain ⟨z,rfl⟩ := i.tate.surjective x
  rw [i.tate_filtered]
  exact ⟨fun ⟨y,hy,e⟩ => i.tate.injective e ▸ hy,fun hz => ⟨z,hz,rfl⟩⟩

private theorem map_equiv {R S : Type} [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    (e : R ≃ₐ[L] S) {M : Submodule L R} {N : Submodule L S}
    (he : ∀ x, e x ∈ N ↔ x ∈ M) : M.map e.toLinearMap = N := by
  apply Submodule.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [he]
  exact ⟨fun ⟨z,hz,h⟩ => e.injective h ▸ hz,fun hy => ⟨y,hy,rfl⟩⟩

theorem associated (q : ℕ) :
    ((grade K G.F q).baseChange L).map (graded L i).toLinearMap = grade L X.F q := by
  rw [graded,AlgEquiv.trans_toLinearMap,Submodule.map_comp,extendGrT_degree]
  exact map_equiv L _ (i.graded_degree q)

variable [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] [Algebra.FiniteType L D]

def ext : L ⊗[K] G.FirstExt ≃ₐ[L] X.FirstExt := (G.extendExt L).trans i.cohomology

theorem degree (q : ℕ) :
    ((G.FirstExtq q).baseChange L).map (ext L i).toLinearMap = X.FirstExtq q := by
  rw [ext,AlgEquiv.trans_toLinearMap,Submodule.map_comp,G.extendExt_degree]
  exact map_equiv L _ (i.cohomology_degree q)

end
end CharTwo.BarFunctor
