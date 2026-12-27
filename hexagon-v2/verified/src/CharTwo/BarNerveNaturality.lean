import CharTwo.BarNerveDegenerate
import CharTwo.BarNerveFamily

/-! Linear coefficient tests commute with the faces and degeneracies. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
variable {P T : Type} [CommRing P] [Algebra K P] [CommRing T] [Algebra K T]
  (φ : A →ₐ[K] A ⊗[K] P) (v : P →ₐ[K] R)

section Lists
variable {X Y : Type} (τ : X → Y) (u : S →ₗ[K] R)
  {F : List X → R} {H : List Y → S}

theorem adjacent_map [Mul X] [Mul Y] (hm : ∀ x y, τ (x*y) = τ x * τ y)
    (h : ∀ l, u (H (l.map τ)) = F l) (l : List X) :
    u (adjacent (l.map τ) H) = adjacent l F := by
  induction l generalizing F H with
  | nil => exact map_zero u
  | cons x l ih =>
    cases l with
    | nil => exact map_zero u
    | cons y l =>
      rw [List.map_cons, List.map_cons, adjacent_cons, adjacent_cons, map_add, ← hm]
      exact congrArg₂ (· + ·) (ih (F := fixing x F) (H := fixing (τ x) H)
        (fun t => h (x::t))) (h (x*y::l))

theorem faces_map [Mul X] [Mul Y] (hm : ∀ x y, τ (x*y) = τ x * τ y)
    (h : ∀ l, u (H (l.map τ)) = F l) (l : List X) :
    u (faces H (l.map τ)) = faces F l := by
  cases l with
  | nil => exact map_zero u
  | cons x l =>
    rw [List.map_cons, faces, faces, map_add, map_add, h]
    have e := h (x::l).dropLast
    rw [List.map_dropLast, List.map_cons] at e
    exact congrArg₂ (· + ·) (congrArg (F l + ·) (adjacent_map τ u hm h (x::l))) e

theorem degeneracy_map [One X] [One Y] (ho : τ 1 = 1)
    (h : ∀ l, u (H (l.map τ)) = F l) (l : List X) :
    u (degeneracy (l.map τ) H) = degeneracy l F := by
  induction l generalizing F H with
  | nil => exact map_zero u
  | cons x l ih =>
    rw [List.map_cons, degeneracy_cons, degeneracy_cons, map_add]
    refine congrArg₂ (· + ·) (ih ?_) ?_
    · intro t
      simp only [Pi.sub_apply, fixing, map_sub]
      rw [← ho]
      exact congrArg₂ (· - ·) (h (x::t)) (h (1::t))
    · rw [← ho]
      exact h (1::1::l)

end Lists

theorem slice_product {B : Type} [CommRing B] [Algebra K B]
    (u : R →ₗ[K] K) (q : B →ₐ[K] S) (t : R ⊗[K] B) :
    q (slice u t) =
      slice u (productMap includeLeft (includeRight.comp q) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r b =>
    rw [slice_tmul, map_smul, productMap_apply_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, slice_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem eval_sliced (u : R →ₗ[K] K) {f f' : Regular G} (h : ∀ n,
    f'.coeff n = slice u (familyCoeff φ v f n)) (l : List (G.Point S)) :
    f'.eval l = slice u (f.eval (l.map (over φ v))) := by
  rw [Regular.eval, h, slice_product, familyCoeff_point, tuple_comp, tuple_atList, List.map_map]
  rfl


end
end CharTwo.Bar.Nerve
