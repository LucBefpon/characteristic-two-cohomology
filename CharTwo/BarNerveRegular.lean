import CharTwo.BarNervePowers

/-!
# Regular inhomogeneous cochains
The underlying vector space is the finite-support sum of the coordinate
rings of all ordered powers. Equality can be checked at all test points,
including the universal tuples on the powers themselves.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

/-- A finite collection of regular functions, one on each power of G. -/
@[ext] structure Regular (_G : AffineGroup K A) where
  coeff : ∀ n, Power K A n
  finite : ∃ N, ∀ n, N < n → coeff n = 0

namespace Regular

def eval (f : Regular G) (l : List (G.Point R)) : R := atList l (f.coeff l.length)

theorem eval_tuple (f : Regular G) (l : List (G.Point R)) {n : ℕ} (h : l.length = n) :
    f.eval l = atTuple l h (f.coeff n) := by
  subst n
  rfl

theorem eval_hom (f : Regular G) (n : ℕ) (a : Power K A n →ₐ[K] R) :
    f.eval (tuple G n a) = a (f.coeff n) := by
  rw [eval_tuple _ _ (tuple_length n a), atTuple_tuple]

theorem eval_generic (f : Regular G) (n : ℕ) :
    f.eval (tuple G n (AlgHom.id K (Power K A n))) = f.coeff n := eval_hom f n _

theorem eval_natural (f : Regular G) (l : List (G.Point R)) (b : R →ₐ[K] S) :
    f.eval (l.map (Point.extend b)) = b (f.eval l) := by
  rw [eval_tuple _ _ (List.length_map (f := Point.extend b) (as := l)),
    atTuple_map _ rfl, atTuple_rfl]
  rfl

theorem eval_finite (f : Regular G) :
    ∃ N, ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      N < l.length → f.eval l = 0 := by
  obtain ⟨n,hn⟩ := f.finite
  exact ⟨n, fun l h => by rw [eval, hn _ h, map_zero]⟩

theorem eval_ext {f g : Regular G}
    (h : ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      f.eval l = g.eval l) : f = g := by
  ext n
  exact (eval_generic f n).symm.trans ((h _).trans (eval_generic g n))

/-- The support condition defined intrinsically, before placing an
algebra structure on regular cochains. -/
def Homogeneous (f : Regular G) (n : ℕ) : Prop := ∀ m, m ≠ n → f.coeff m = 0

theorem homogeneous_iff (f : Regular G) (n : ℕ) :
    f.Homogeneous n ↔ ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      l.length ≠ n → f.eval l = 0 := by
  constructor
  · intro h R _ _ l hl
    rw [eval, h _ hl, map_zero]
  · intro h m hm
    rw [← eval_generic]
    exact h _ (by simpa using hm)

/-- Pointwise normalization, including points over nonreduced test rings. -/
def Normalized (f : Regular G) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (l r : List (G.Point R)), f.eval (l ++ 1 :: r) = 0

/-- Every natural test-algebra family of uniformly bounded degree comes
from exactly one finite-support collection of coordinate functions. -/
theorem represent
    (F : ∀ {R : Type} [CommRing R] [Algebra K R], List (G.Point R) → R)
    (hnat : ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (l : List (G.Point R)) (u : R →ₐ[K] S), F (l.map (Point.extend u)) = u (F l))
    (hfin : ∃ N, ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      N < l.length → F l = 0) :
    ∃! f : Regular G, ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      f.eval l = F l := by
  let f : Regular G := ⟨fun n => F (tuple G n (AlgHom.id K (Power K A n))), by
    obtain ⟨N,hN⟩ := hfin
    exact ⟨N, fun n hn => hN _ (by simpa using hn)⟩⟩
  have hf : ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      f.eval l = F l := by
    intro R _ _ l
    change atList l (F (tuple G l.length (AlgHom.id K (Power K A l.length)))) = F l
    rw [← hnat, ← tuple_comp, AlgHom.comp_id, tuple_atList]
  exact ⟨f, hf, fun g hg => eval_ext fun l => (hg l).trans (hf l).symm⟩

end Regular

end
end CharTwo.Bar.Nerve
