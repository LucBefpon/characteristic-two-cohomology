import CharTwo.BarNerveConvolution

/-!
# Ordinary inhomogeneous faces
For trivial coefficients the two outside faces drop an argument, and
each inside face takes the product of consecutive arguments in order.
Every sign is positive in characteristic two.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

section Lists
variable {X : Type} [Mul X]

/-- Sum over adjacent products. The recursion counts each adjacent
pair once, including the first pair and skipping the two end faces. -/
def adjacent : List X → (List X → R) →ₗ[R] R
  | [] => 0
  | [_] => 0
  | x::y::l => {
    toFun f := adjacent (y::l) (fixing x f) + f (x*y::l)
    map_add' f g := by
      change adjacent (y::l) (fixing x f + fixing x g) + (f (x*y::l) + g (x*y::l)) = _
      rw [map_add, add_add_add_comm]
    map_smul' c f := by
      change adjacent (y::l) (c • fixing x f) + c • f (x*y::l) = c • _
      rw [map_smul, smul_add] }

theorem adjacent_cons (x y : X) (l : List X) (F : List X → R) :
    adjacent (x::y::l) F = adjacent (y::l) (fixing x F) + F (x*y::l) := by
  rw [adjacent]
  rfl

/-- The full inhomogeneous differential on test-algebra functions. -/
def faces (F : List X → R) : List X → R
  | [] => 0
  | x :: l => F l + adjacent (x::l) F + F (x::l).dropLast

omit [Mul X] in
theorem cup_last (g : List X → R) (h0 : g [] = 0) (h1 : ∀ a, g [a] = 1)
    (h2 : ∀ a b l, g (a::b::l) = 0) (f : List X → R) (x : X) (l : List X) :
    cup g (x::l) f = f (x::l).dropLast := by
  induction l generalizing x f with
  | nil => rw [cup_cons, cup_nil, h0, h1, mul_one, mul_zero, add_zero]; rfl
  | cons y l ih =>
    rw [cup_cons, h2, mul_zero, zero_add, ih]
    rfl

end Lists

variable [Module.Finite K A]

theorem value_adjacent (f : Cochain K G.Dual) (l : List (G.Point R)) :
    value l (d K G.Dual f) = adjacent l (observe R f) := by
  induction l generalizing f with
  | nil => rw [value_nil, d_nil, map_zero]; rfl
  | cons x l ih =>
    cases l with
    | nil => exact value_d_single f x
    | cons y l =>
      rw [value_d_cons, adjacent_cons, observe_fixing, map_sum]
      simp only [ih, map_smul, smul_eq_mul]
      rfl

theorem value_edge_left (f : Cochain K G.Dual) (x : G.Point R) (l : List (G.Point R)) :
    value (x::l) (edge (Dual.augmentation G) * f) = value l f := by
  exact (value_letter_mul (1 : A) x l f).trans (by rw [map_one, one_mul])

theorem value_edge_right (f : Cochain K G.Dual) (x : G.Point R) (l : List (G.Point R)) :
    value (x::l) (f * edge (Dual.augmentation G)) = value (x::l).dropLast f := by
  rw [value_cup]
  refine cup_last _ ?_ ?_ ?_ _ x l
  · exact (value_nil _).trans (by rw [edge_nil, map_zero])
  · intro a
    exact (value_testLetter (1 : A) a).trans (map_one _)
  · intro a b t
    exact (value_mem_iff _ _).mp (edge_mem (Dual.augmentation G)) _ (by simp)

theorem value_faces (f : Cochain K G.Dual) (l : List (G.Point R)) :
    value l (delta (Dual.augmentation G) f) = faces (observe R f) l := by
  cases l with
  | nil => rw [value_nil, delta_nil, map_zero]; rfl
  | cons x l =>
    rw [delta_apply, map_add, map_add, value_adjacent, value_edge_left,
      value_edge_right, add_comm (adjacent _ _), faces]
    rfl

namespace Regular

/-- The full differential of regular functions. -/
abbrev d (G : AffineGroup K A) := differential (Dual.augmentation G) (functions G)

/-- Equality of regular functions is detected on all commutative test
algebras, so these formulas characterize the differential uniquely. -/
theorem eval_d (f : Regular G) (l : List (G.Point R)) :
    (d G f).eval l = faces f.eval l := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  rw [d, differential_e, eval_functions, value_faces]
  rfl

theorem d_unique (f g : Regular G)
    (h : ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      g.eval l = faces f.eval l) : g = d G f :=
  eval_ext fun l => (h l).trans (eval_d f l).symm

theorem d_homogeneous {f : Regular G} {n : ℕ} (h : f.Homogeneous n) :
    (d G f).Homogeneous (n+1) := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  rw [d, differential_e, functions_homogeneous]
  exact delta_mem _ ((functions_homogeneous _ _).mp h)

theorem d_normalized [CharP K 2] {f : Regular G} (h : f.Normalized) :
    (d G f).Normalized := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  rw [d, differential_e, functions_normalized]
  exact normalized_delta _ ((functions_normalized _).mp h)

end Regular


end
end CharTwo.Bar.Nerve
