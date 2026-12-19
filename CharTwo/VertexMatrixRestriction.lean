import CharTwo.VertexUnitriangular

/-!
# Restriction of matrix embeddings to arbitrary closed subgroup schemes

This construction allows infinite-dimensional coordinate algebras.
The action on test points is composition, and a matrix realization
restricts to a matrix realization of every closed subgroup.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A B M S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B} (V : G.Representation M) (f : D.Hom G)

def pullCoefficients : M →ₗ[K] M ⊗[K] B :=
  (TensorProduct.map LinearMap.id f.pull.toLinearMap).comp V.coact

theorem pull_slice (u : D.Dual) (x : M) :
    Bar.FiniteGroup.slice u.lin (V.pullCoefficients f x) = V.action (f.dual u) x := by
  rw [pullCoefficients,LinearMap.comp_apply,Comodule.action_apply]
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul m a => rw [TensorProduct.map_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple];rfl

def pullAlong : D.Representation M where
  coact := V.pullCoefficients f
  counit := by
    intro x
    exact (V.pull_slice f 1 x).trans (by rw [map_one,map_one,one_apply_eq_self])
  coassoc := by
    intro x
    apply slice_ext_right
    intro v
    apply slice_ext_right
    intro u
    rw [Bar.FiniteGroup.slice_map]
    let a := Dual.ofLin D u
    let b := Dual.ofLin D v
    refine Eq.trans ?_ (slice_coproduct D a b _).symm
    change Bar.FiniteGroup.slice a.lin (V.pullCoefficients f
      (Bar.FiniteGroup.slice b.lin (V.pullCoefficients f x))) = _
    rw [V.pull_slice,V.pull_slice,V.pull_slice,map_mul,map_mul,mul_apply_eq_comp]

theorem pull_test (g : D.Point S) :
    (V.pullAlong f).onTest S g = V.onTest S (f.point g) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  rw [onTest_tmul,onTest_tmul]
  apply congrArg (s • ·)
  change specialize _ (TensorProduct.map LinearMap.id f.pull.toLinearMap (V.coact x)) = _
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul m a => rfl

theorem pull_coeff (u : M →ₗ[K] K) (x : M) :
    (V.pullAlong f).coeff u x = f.pull (V.coeff u x) := by
  rw [coeff,coeff,LinearMap.comp_apply,LinearMap.comp_apply]
  change CharTwo.slice u (TensorProduct.map LinearMap.id f.pull.toLinearMap (V.coact x)) = _
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul m a => rw [TensorProduct.map_tmul,slice_tmul,slice_tmul,map_smul];rfl

theorem MatrixEmbedding.pull {V : G.Representation M} {f : D.Hom G}
    (h : V.MatrixEmbedding) (hf : f.ClosedImmersion) : (V.pullAlong f).MatrixEmbedding := by
  let W := V.pullAlong f
  let U := Algebra.adjoin K {b : B | ∃ (u : M →ₗ[K] K) (x : M), W.coeff u x = b}
  have e : Algebra.adjoin K {a : A | ∃ (u : M →ₗ[K] K) (x : M), V.coeff u x = a} ≤
      U.comap f.pull := by
    apply Algebra.adjoin_le
    rintro _ ⟨u,x,rfl⟩
    exact Algebra.subset_adjoin ⟨u,x,V.pull_coeff f u x⟩
  rw [show Algebra.adjoin K {a : A | ∃ (u : M →ₗ[K] K) (x : M), V.coeff u x = a} = ⊤ from h] at e
  apply top_unique
  intro b _
  obtain ⟨a,rfl⟩ := hf b
  exact e (show a ∈ (⊤ : Subalgebra K A) from Algebra.mem_top)

end
end CharTwo.AffineGroup.Representation
