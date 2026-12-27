import CharTwo.BarNerveTensor
import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance

/-!
# The cochain isomorphism on all finite affine group schemes
The cup algebra structure on functions is transported from the tensor
algebra. The formulas in the following modules compute this product
and the differential on every test algebra.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

def regular (f : Cochain K G.Dual) : Regular G where
  coeff n := coefficient G n f
  finite := by
    obtain ⟨N,hN⟩ := f.bounded
    exact ⟨N, fun n h => (coefficient_zero_iff f n).mpr fun l hl => hN l (by omega)⟩

theorem regular_injective (G : AffineGroup K A) :
    Function.Injective (regular (G := G)) := by
  intro f g h
  ext l
  exact (coefficient_eq_iff f g l.length).mp (congrArg (fun x => x.coeff l.length) h) l rfl

theorem regular_surjective (G : AffineGroup K A) :
    Function.Surjective (regular (G := G)) := by
  intro z
  obtain ⟨N,hN⟩ := z.finite
  choose f hf he using fun n => coefficient_onto G n (z.coeff n)
  refine ⟨∑ n ∈ Finset.range (N+1), f n, ?_⟩
  apply Regular.ext
  funext m
  change coefficient G m (∑ n ∈ Finset.range (N+1), f n) = z.coeff m
  rw [map_sum]
  by_cases hm : m ≤ N
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      (fun n _ hn => coefficient_other (hf n) (Ne.symm hn)), he]
  · rw [hN _ (Nat.lt_of_not_ge hm)]
    exact Finset.sum_eq_zero fun n hn => coefficient_other (hf n) (by
      have := Finset.mem_range.mp hn
      omega)

def asFunctions (G : AffineGroup K A) : Cochain K G.Dual ≃ Regular G :=
  Equiv.ofBijective regular ⟨regular_injective G, regular_surjective G⟩

instance regularRing : Ring (Regular G) := (asFunctions G).symm.ring
instance regularAlgebra : Algebra K (Regular G) := Equiv.algebra K (asFunctions G).symm

/-- Full distribution cochains as regular functions on ordered powers. -/
def functions (G : AffineGroup K A) : Cochain K G.Dual ≃ₐ[K] Regular G :=
  (Equiv.algEquiv K (asFunctions G).symm).symm

@[simp] theorem functions_coeff (f : Cochain K G.Dual) (n : ℕ) :
    (functions G f).coeff n = coefficient G n f := rfl

theorem functions_homogeneous (f : Cochain K G.Dual) (n : ℕ) :
    (functions G f).Homogeneous n ↔ f ∈ piece K G.Dual n := by
  constructor
  · intro h
    exact fun l hl => (coefficient_zero_iff f _).mp (h _ hl) l rfl
  · exact fun h _ hm => coefficient_other h hm

/-- Equivalence of the vector spaces in each individual degree. -/
def degreeFunctions (G : AffineGroup K A) (n : ℕ) :
    piece K G.Dual n ≃ₗ[K] Power K A n :=
  LinearEquiv.ofBijective ((coefficient G n).comp (piece K G.Dual n).subtype)
    ⟨by
      intro f g h
      apply Subtype.ext
      ext l
      by_cases hl : l.length = n
      · exact (coefficient_eq_iff f.val g.val n).mp h l hl
      · exact (mem_piece.mp f.prop _ hl).trans (mem_piece.mp g.prop _ hl).symm,
      fun z => by
        obtain ⟨f,hf,he⟩ := coefficient_onto G n z
        exact ⟨⟨f,hf⟩,he⟩⟩

/-- Evaluation of a full cochain on a tuple of scheme points. -/
def value (l : List (G.Point R)) : Cochain K G.Dual →ₗ[K] R :=
  (atList l).toLinearMap.comp (coefficient G l.length)

@[simp] theorem eval_functions (f : Cochain K G.Dual) (l : List (G.Point R)) :
    (functions G f).eval l = value l f := rfl

theorem value_eq (l : List (G.Point R)) (f : Cochain K G.Dual) :
    value l f = atList l (coefficient G l.length f) := rfl

theorem value_natural (f : Cochain K G.Dual) (l : List (G.Point R)) (b : R →ₐ[K] S) :
    value (l.map (Point.extend b)) f = b (value l f) :=
  Regular.eval_natural (functions G f) l b

theorem value_ext {f g : Cochain K G.Dual}
    (h : ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      value l f = value l g) : f = g :=
  (functions G).injective (Regular.eval_ext h)

theorem value_mem_iff (f : Cochain K G.Dual) (n : ℕ) :
    f ∈ piece K G.Dual n ↔ ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)),
      l.length ≠ n → value l f = 0 :=
  (functions_homogeneous f n).symm.trans ((functions G f).homogeneous_iff n)

theorem value_nil (f : Cochain K G.Dual) :
    value ([] : List (G.Point R)) f = algebraMap K R (f []) := rfl

theorem value_cons (x : G.Point R) (l : List (G.Point R)) (f : Cochain K G.Dual) :
    value (x :: l) f = ∑ i, x.eval (bvec K A i) * value l (shift (functional G i) f) := by
  change productMap x.eval (atList l) (coefficient G (l.length+1) f) = _
  rw [coefficient_succ, map_sum]
  exact Finset.sum_congr rfl fun i _ => productMap_apply_tmul _ _ _ _

theorem value_letter_mul (a : A) (x : G.Point R) (l : List (G.Point R))
    (f : Cochain K G.Dual) :
    value (x :: l) (letter (testLetter G a) * f) = x.eval a * value l f := by
  change productMap x.eval (atList l) (coefficient G (l.length+1) _) = _
  rw [coefficient_letter_mul, productMap_apply_tmul]
  rfl

/-- In particular, degree-one evaluation is the usual coordinate function. -/
@[simp] theorem value_testLetter (a : A) (x : G.Point R) :
    value [x] (letter (testLetter G a)) = x.eval a := by
  have h := value_letter_mul a x [] 1
  simpa only [mul_one, value_nil, Cochain.one_apply, Raw.unit_nil, map_one] using h

/-- Evaluation of a function is linear, including finite sums. -/
def evalLinear (l : List (G.Point R)) : Regular G →ₗ[K] R :=
  (value l).comp (functions G).symm.toLinearMap

@[simp] theorem evalLinear_apply (l : List (G.Point R)) (f : Regular G) :
    evalLinear l f = f.eval l := by
  obtain ⟨g,rfl⟩ := (functions G).surjective f
  change value l ((functions G).symm (functions G g)) = _
  rw [AlgEquiv.symm_apply_apply, eval_functions]


end
end CharTwo.Bar.Nerve
