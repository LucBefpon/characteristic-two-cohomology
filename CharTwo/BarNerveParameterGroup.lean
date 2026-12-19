import CharTwo.BarNerveParameters

/-!
# The height-one additive parameter and the restricted square
For arbitrary coefficient rings, the vector gives an additive family
of square-zero arguments after every change of test ring exactly when
the equations of the restricted square vanish.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

theorem infinitesimal_pair (p : G.Q →ₐ[K] R) (s t : SquareParam R) (w : A ⊗[K] A) :
    productMap (G.infinitesimal p s).eval (G.infinitesimal p t).eval w =
      productMap (1 : G.Point R).eval (1 : G.Point R).eval w +
      s.val * pair (G.vector p) (1 : G.Point R).eval.toLinearMap w +
      t.val * pair (1 : G.Point R).eval.toLinearMap (G.vector p) w +
      s.val * t.val * pair (G.vector p) (G.vector p) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [productMap_apply_tmul, pair_tmul, infinitesimal_eval, Point.one_eval,
      AlgHom.toLinearMap_apply, vector_apply]
    ring
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    ring

theorem infinitesimal_product (p : G.Q →ₐ[K] R) (s t : SquareParam R) (a : A) :
    (G.infinitesimal p s * G.infinitesimal p t).eval a =
      (G.infinitesimal p (s.plus K t)).eval a +
        s.val * t.val * p (G.polyD.d (G.linearJet a)) := by
  rw [Point.mul_eval, infinitesimal_pair, ← Point.mul_eval, one_mul, vector_square]
  change (1 : G.Point R).eval a +
    s.val * G.conv (G.vector p) ((Algebra.ofId K R).comp G.ε).toLinearMap a +
    t.val * G.conv ((Algebra.ofId K R).comp G.ε).toLinearMap (G.vector p) a + _ = _
  rw [conv_mul_one, conv_one_mul, infinitesimal_eval, vector_apply, Point.one_eval, conv_apply]
  change _ = algebraMap K R (G.ε a) + (s.val + t.val) * _ + _
  ring

theorem nerveTangent_product (p : G.Q →ₐ[K] R) (s t : SquareParam R) (a : A) :
    (G.nerveTangent p s * G.nerveTangent p t).eval (G.π a) =
      (G.nerveTangent p (s.plus K t)).eval (G.π a) +
        s.val * t.val * p (G.polyD.d (G.linearJet a)) := by
  change (G.firstInclusion.point (G.nerveTangent p s * G.nerveTangent p t)).eval a = _
  rw [map_mul, nerveTangent_inclusion, nerveTangent_inclusion, infinitesimal_product]
  rfl

theorem nerveTangent_add (p : G.Q →ₐ[K] R) (h : G.polyD.equations ≤ RingHom.ker p)
    (s t : SquareParam R) :
    G.nerveTangent p s * G.nerveTangent p t = G.nerveTangent p (s.plus K t) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  obtain ⟨a,rfl⟩ := G.π_surjective b
  rw [nerveTangent_product, show p (G.polyD.d (G.linearJet a)) = 0 from
    h (Ideal.subset_span ⟨_,rfl⟩), mul_zero, add_zero]

theorem nerveTangent_additive_iff (p : G.Q →ₐ[K] R) :
    (∀ {S : Type} [CommRing S] [Algebra K S] (r : R →ₐ[K] S) (s t : SquareParam S),
      G.nerveTangent (r.comp p) s * G.nerveTangent (r.comp p) t =
        G.nerveTangent (r.comp p) (s.plus K t)) ↔
    G.polyD.equations ≤ RingHom.ker p := by
  constructor
  · intro h
    rw [vector_equations]
    apply LinearMap.ext
    intro a
    rw [← vector_square, LinearMap.zero_apply]
    apply SquareParam.detect (K := K) 2
    intro S _ _ r l hl
    obtain _ | ⟨s,_ | ⟨t,_ | ⟨w,l⟩⟩⟩ := l <;> simp at hl
    have e := G.nerveTangent_product (r.comp p) s t a
    rw [h, AlgHom.comp_apply] at e
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_zero,
      mul_zero]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  · intro h S _ _ r s t
    apply G.nerveTangent_add
    intro a ha
    change r (p a) = 0
    rw [show p a = 0 from h ha, map_zero]


end
end CharTwo.AffineGroup
