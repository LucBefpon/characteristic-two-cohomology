import CharTwo.BarNervePoints

/-!
# The ordinary product of regular inhomogeneous cochains
All splits of a word enter in the total complex. In degrees p and q,
only the first p and last q arguments respectively survive.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

section Lists
variable {X : Type}

def fixing (x : X) (F : List X → R) : List X → R := fun l => F (x :: l)

def cup (g : List X → R) : List X → (List X → R) →ₗ[R] R
  | [] => {
    toFun f := f [] * g []
    map_add' f h := add_mul (f []) (h []) (g [])
    map_smul' c f := mul_assoc c (f []) (g []) }
  | x :: l => {
    toFun f := f [] * g (x :: l) + cup g l (fixing x f)
    map_add' f h := by
      change (f [] + h []) * g (x :: l) + cup g l (fixing x f + fixing x h) = _
      rw [add_mul, map_add, add_add_add_comm]
    map_smul' c f := by
      change (c * f []) * g (x :: l) + cup g l (c • fixing x f) = c • _
      rw [mul_assoc, map_smul, smul_add]; rfl }

theorem cup_nil (f g : List X → R) : cup g [] f = f [] * g [] := rfl

theorem cup_cons (f g : List X → R) (x : X) (l : List X) :
    cup g (x::l) f = f [] * g (x::l) + cup g l (fixing x f) := by rw [cup]; rfl

theorem cup_split (f g : List X → R) (l r : List X)
    (h : ∀ a, a.length ≠ l.length → f a = 0) : cup g (l++r) f = f l * g r := by
  induction l generalizing f with
  | nil =>
    have e : ∀ x, fixing x f = 0 := fun x => funext fun t => h (x::t) (by simp)
    cases r with
    | nil => rfl
    | cons x r => rw [List.nil_append, cup_cons, e, map_zero, add_zero]
  | cons x l ih =>
    rw [List.cons_append, cup_cons, h [] (by simp), zero_mul, zero_add]
    exact ih _ (fun a ha => h (x::a) (by simpa using ha))

end Lists

variable [Module.Finite K A]
open Cochain

/-- Values of a full distribution cochain as a function of tuples. -/
def observe (R : Type) [CommRing R] [Algebra K R] (f : Cochain K G.Dual) :
    List (G.Point R) → R := fun l => value l f

theorem observe_fixing (x : G.Point R) (f : Cochain K G.Dual) :
    fixing x (observe R f) =
      ∑ i, x.eval (bvec K A i) • observe R (shift (functional G i) f) := by
  funext l
  rw [Finset.sum_apply]
  exact value_cons x l f

omit [Module.Finite K A] in
theorem shift_product (u : G.Dual) (f g : Cochain K G.Dual) :
    shift u (f*g) = f [] • shift u g + shift u f * g :=
  Cochain.ext (mul_cons f g u)

theorem value_cup (f g : Cochain K G.Dual) (l : List (G.Point R)) :
    value l (f*g) = cup (observe R g) l (observe R f) := by
  induction l generalizing f with
  | nil => rw [value_nil, mul_nil, map_mul, cup_nil]; rfl
  | cons x l ih =>
    rw [value_cons, cup_cons, observe_fixing, map_sum]
    simp only [shift_product, map_add, map_smul, mul_add, ih, Finset.sum_add_distrib]
    change _ = algebraMap K R (f []) * value (x::l) g + _
    rw [value_cons, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_left_comm]

theorem value_cup_append {p : ℕ} {f : Cochain K G.Dual} (hf : f ∈ piece K G.Dual p)
    (g : Cochain K G.Dual) (l r : List (G.Point R)) (hl : l.length = p) :
    value (l ++ r) (f*g) = value l f * value r g := by
  rw [value_cup]
  subst p
  exact cup_split _ _ _ _ ((value_mem_iff f _).mp hf)

theorem Regular.eval_cup (f g : Regular G) (l : List (G.Point R)) :
    (f*g).eval l = cup g.eval l f.eval := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  obtain ⟨g,rfl⟩ := (functions G).surjective g
  rw [← map_mul]
  exact value_cup f g l

theorem Regular.eval_cup_append {p : ℕ} {f : Regular G} (hf : f.Homogeneous p)
    (g : Regular G) (l r : List (G.Point R)) (hl : l.length = p) :
    (f*g).eval (l++r) = f.eval l * g.eval r := by
  subst p
  exact (f.eval_cup g _).trans (cup_split _ _ _ _ ((f.homogeneous_iff _).mp hf))


end
end CharTwo.Bar.Nerve
