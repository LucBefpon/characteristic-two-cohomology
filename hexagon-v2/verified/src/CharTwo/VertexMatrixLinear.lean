import CharTwo.VertexInducedAction
import CharTwo.SymbolIndexReductive

/-!
# A faithful finite-dimensional representation on the entire group functor

Take the finite space of translates of algebra generators. Evaluation
at the identity on the left regular coaction recovers their images
under inversion. Hence the matrix coefficients generate the coordinate
algebra. Faithfulness then holds after every extension of scalars.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A M S : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

namespace Representation
variable (V : G.Representation M)

def MatrixEmbedding : Prop :=
  Algebra.adjoin K {a : A | ∃ (u : M →ₗ[K] K) (x : M), V.coeff u x = a} = ⊤

theorem coeff_onTest (u : M →ₗ[K] K) (x : M) (g : G.Point S) :
    g.eval (V.coeff u x) =
      LinearMap.liftBaseChange S ((Algebra.ofId K S).toLinearMap.comp u)
        (V.onTest S g (1 ⊗ₜ[K] x)) := by
  rw [onTest_tmul,one_smul,coeff,LinearMap.comp_apply]
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul m a =>
    rw [slice_tmul,specialize_tmul,LinearMap.liftBaseChange_tmul,map_smul,Algebra.smul_def,smul_eq_mul]
    exact mul_comm (algebraMap K S (u m)) (g.eval a)

theorem MatrixEmbedding.faithful {V : G.Representation M} (h : V.MatrixEmbedding) :
    Function.Injective (V.onTest S) := by
  intro g k e
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top h
  rintro _ ⟨u,x,rfl⟩
  rw [V.coeff_onTest,V.coeff_onTest,e]

theorem MatrixEmbedding.on_points {V : G.Representation M} (h : V.MatrixEmbedding) :
    Function.Injective V.onPoints := by
  intro g k e
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top h
  rintro _ ⟨u,x,rfl⟩
  exact (slice_exchange u g.eval.toLinearMap (V.coact x)).symm.trans
    ((congrArg (fun T : Module.End K M => u (T x)) e).trans
      (slice_exchange u k.eval.toLinearMap (V.coact x)))

theorem MatrixEmbedding.regular (u : M →ₗ[K] K) (x : M) :
    G.Regular (fun g : G.Point K => u (V.onPoints g x)) := by
  refine ⟨1,fun _ => V.coeff u x,fun _ => 1,fun g => ?_⟩
  simp only [Fin.sum_univ_one,one_mul]
  exact slice_exchange u g.eval.toLinearMap (V.coact x)

end Representation

variable [Algebra.FiniteType K A]

theorem finite_matrix_embedding (hd : G.separating) :
    ∃ W : Submodule K A, Module.Finite K W ∧ ∃ V : G.Representation W,
      V.MatrixEmbedding ∧ V.Intertwines G.leftRegular.rep W.subtype := by
  obtain ⟨W,hW,st,gen⟩ := G.finite_generators
  have he (g : G.Point K) (x : W) :
      G.leftRegular.rep.onPoints g (W.subtype x) = W.subtype (st.restrict g x) := by
    rw [G.leftRegular_points]
    rfl
  obtain ⟨V,⟨hV,hv⟩,_⟩ := Representation.restrict_points hd G.leftRegular.rep W.subtype
    W.subtype_injective st.restrict he
  refine ⟨W,hW,V,?_,hV⟩
  let u := G.ε.toLinearMap.comp W.subtype
  have hσ (x : W) : V.coeff u x = G.σ x.val := by
    apply hd
    intro g
    have e : g.eval (V.coeff u x) = u (V.onPoints g x) :=
      (slice_exchange u g.eval.toLinearMap (V.coact x)).symm
    rw [e,hv]
    change G.ε (G.regularL g x.val) = _
    rw [←G.regular_one,G.regular_left,mul_one,G.regular_apply,Point.inv_eval]
  let C := Algebra.adjoin K {a : A | ∃ (f : W →ₗ[K] K) (x : W), V.coeff f x = a}
  have h : Algebra.adjoin K (W : Set A) ≤ C.comap G.σ := by
    apply Algebra.adjoin_le
    intro a ha
    exact Algebra.subset_adjoin ⟨u,⟨a,ha⟩,hσ ⟨a,ha⟩⟩
  rw [gen] at h
  change C = ⊤
  apply top_unique
  intro a _
  have ha : G.σ (G.σ a) ∈ C := h (show G.σ a ∈ (⊤ : Subalgebra K A) from Algebra.mem_top)
  rwa [G.involutive] at ha

end
end CharTwo.AffineGroup
