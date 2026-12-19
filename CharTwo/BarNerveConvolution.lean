import CharTwo.BarNerveCup

/-! The adjacent multiplication face on arbitrary algebra-valued points. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

theorem pair_expand (x y : G.Point R) (t : A ⊗[K] A) :
    productMap x.eval y.eval t =
    ∑ i, x.eval (bvec K A i) * ∑ j, y.eval (bvec K A j) *
      algebraMap K R (pair (functional G i).lin (functional G j).lin t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hs, ht]
  | tmul a b =>
    rw [productMap_apply_tmul, point_expand x a, point_expand y b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pair_tmul, map_mul]; ring

theorem product_expand (x y : G.Point R) (a : A) :
    (x*y).eval a = ∑ i, x.eval (bvec K A i) * ∑ j, y.eval (bvec K A j) *
      algebraMap K R ((functional G i * functional G j).lin a) :=
  pair_expand x y (G.Δ a)

theorem value_product (x y : G.Point R) (l : List (G.Point R)) (f : Cochain K G.Dual) :
    value (x*y::l) f = ∑ i, x.eval (bvec K A i) * ∑ j, y.eval (bvec K A j) *
      value l (shift (functional G i * functional G j) f) := by
  let I := Fin (Module.finrank K A)
  let u : I × I → G.Dual := fun p => functional G p.1 * functional G p.2
  let c : I × I → R := fun p => x.eval (bvec K A p.1) * y.eval (bvec K A p.2)
  have h : ∀ a, (x*y).eval a = ∑ p, c p * algebraMap K R ((u p).lin a) := by
    intro a
    rw [product_expand, Fintype.sum_prod_type]
    simp only [c, u, I, Finset.mul_sum, mul_assoc]
  rw [value_split (x*y) u c h, Fintype.sum_prod_type]
  simp only [c, u, I, Finset.mul_sum, mul_assoc]

omit [Module.Finite K A] in
theorem shift_d_cons (u v : G.Dual) (f : Cochain K G.Dual) :
    shift v (shift u (d K G.Dual f)) =
      shift v (d K G.Dual (shift u f)) + shift (u*v) f :=
  Cochain.ext (fun l => d_cons f u (v::l))

theorem value_d_single (f : Cochain K G.Dual) (x : G.Point R) :
    value [x] (d K G.Dual f) = 0 := by
  rw [value_cons]
  simp [value_nil, d_cons]

theorem value_d_cons (f : Cochain K G.Dual) (x y : G.Point R) (l : List (G.Point R)) :
    value (x::y::l) (d K G.Dual f) =
      (∑ i, x.eval (bvec K A i) * value (y::l) (d K G.Dual (shift (functional G i) f))) +
        value (x*y::l) f := by
  rw [value_cons, value_product]
  simp only [value_cons y, shift_d_cons, map_add, mul_add, Finset.sum_add_distrib]


end
end CharTwo.Bar.Nerve
