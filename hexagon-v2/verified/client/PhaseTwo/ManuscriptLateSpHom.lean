import PhaseTwo.ManuscriptLateSpInterleave

/-! # Theorem 12.6, the morphism to the symplectic group

The group law on regular matrix coefficients follows by separation
in both arguments. Thus the morphism respects multiplication on all
test rings, and action on bases gives surjectivity on field points.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.AffineGroup
open Orthogonal
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {M : Model G n} {hn : 0 < n}
open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
open scoped TensorProduct
open Algebra.TensorProduct

theorem model_comul (M : Model G n) (h : G.separating) (a b : Slot n) :
    G.Δ (M.mat a b) = ∑ k, M.mat k b ⊗ₜ[K] M.mat a k := by
  apply h.specialize_ext
  intro y
  apply h
  intro x
  have ht (t : A ⊗[K] A) : x.eval (specialize A y t) = productMap x.eval y.eval t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,map_add,hs,ht,map_add]
    | tmul a b => rw [specialize_simple,map_smul,smul_eq_mul,mul_comm,productMap_apply_tmul]
  rw [ht,← Point.mul_eval,M.matrix,M.mul,ht,map_sum]
  have he : M.op x (M.op y (vec K a)) =
      ∑ k, M.op y (vec K a) k • M.op x (vec K k) := by
    simpa only [map_sum,map_smul] using congrArg (M.op x) (sum_vec (M.op y (vec K a))).symm
  rw [he,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [productMap_apply_tmul,M.matrix,M.matrix,Pi.smul_apply,smul_eq_mul,mul_comm]

def pull (M : Model G n) (h : G.separating) : Coord K n →ₐ[K] A :=
  evaluate K (⟨matrix M,matrix_form M h⟩ : Mat n A)

theorem pull_entry (M : Model G n) (h : G.separating) (a b : Slot n) :
    pull M h (entry K n (place b) (place a)) = M.mat a b :=
  (eval_entry K _ _ _).trans (matrix_entry M a b)

def hom (M : Model G n) (h : G.separating) : G.Hom (group K n) where
  pull := pull M h
  product := by
    intro S _ _ x y
    apply Point.ext
    apply hom_ext
    intro i j
    obtain ⟨b,rfl⟩ := (place_bijective n).2 i
    obtain ⟨a,rfl⟩ := (place_bijective n).2 j
    rw [entry_mul,← Equiv.sum_comp (order n)]
    change (x*y).eval (pull M h (entry K n (place b) (place a))) =
      ∑ k, x.eval (pull M h (entry K n (place b) (place k))) *
        y.eval (pull M h (entry K n (place k) (place a)))
    simp only [pull_entry,Point.mul_eval,model_comul M h,map_sum,productMap_apply_tmul]

theorem hom_entry (M : Model G n) (h : G.separating) (a b : Slot n) :
    (hom M h).pull (entry K n (place b) (place a)) = M.mat a b := pull_entry M h _ _

theorem hom_surjective [CharP K 2] (h : Elementary M hn) (hs : G.separating) :
    Function.Surjective ((hom M hs).point (R := K)) := by
  intro y
  let Y := points K n K y
  obtain ⟨g,hg⟩ := realizes h ((polar_matrix Y.val).mp Y.prop)
  refine ⟨g,(points K n K).injective (Subtype.ext ?_)⟩
  ext i j
  obtain ⟨b,rfl⟩ := (place_bijective n).2 i
  obtain ⟨a,rfl⟩ := (place_bijective n).2 j
  rw [points_entry,Hom.point_eval,hom_entry,M.matrix,hg]
  rfl
end
end PhaseTwo.ManuscriptLate.Sp
