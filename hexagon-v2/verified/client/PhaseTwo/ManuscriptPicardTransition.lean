import PhaseTwo.ManuscriptPicardSplit

/-!
# Trivializations and their transition function

These are the elementary identities needed for descent of an invertible
module. They hold after base change to arbitrary commutative rings,
including nonreduced rings of points of infinitesimal group schemes.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {R A L ι κ τ : Type} [CommRing R] [CommRing A]
    [Field L] [Algebra R L] [IsFractionRing R L] {I J : Submodule R L}

theorem trace (h : I*J = 1) :
    ∃ (τ : Type) (_ : Fintype τ) (x : τ → I) (y : τ → J), ∑ i, pair h (x i) (y i) = 1 := by
  have he : ∀ a ∈ I * J, ∃ (τ : Type) (_ : Fintype τ) (x : τ → I) (y : τ → J),
      algebraMap R L (∑ i, pair h (x i) (y i)) = a := by
    intro a ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      refine ⟨Unit,inferInstance,fun _ => ⟨x,hx⟩,fun _ => ⟨y,hy⟩,?_⟩
      simp only [Fintype.sum_unique,pair_map]
    · intro a b ha hb
      obtain ⟨τ,_,x,y,rfl⟩ := ha
      obtain ⟨τ',_,x',y',rfl⟩ := hb
      exact ⟨τ ⊕ τ',inferInstance,Sum.elim x x',Sum.elim y y',by
        rw [Fintype.sum_sum_type,map_add]; rfl⟩
  obtain ⟨τ,ht,x,y,hxy⟩ := he 1 (by rw [h]; exact Submodule.one_le.mp le_rfl)
  exact ⟨τ,ht,x,y,IsFractionRing.injective R L (hxy.trans (map_one _).symm)⟩

theorem traced (h : I*J = 1) (f : R →+* A) {u : I → A} {v : J → A}
    (he : ∀ i j, f (pair h i j) = u i * v j) :
    ∃ (τ : Type) (_ : Fintype τ) (x : τ → I) (y : τ → J), ∑ i, u (x i)*v (y i) = 1 := by
  obtain ⟨τ,ht,x,y,hxy⟩ := trace h
  exact ⟨τ,ht,x,y,by simp only [← he,← map_sum,hxy,map_one]⟩

variable [Fintype τ] {x : τ → ι} {y : τ → κ}
    {u U : ι → A} {v V : κ → A}

theorem unit_ratio (he : ∀ i j, U i * V j = u i * v j)
    (ht : ∑ i, u (x i) * v (y i) = 1) :
    ∃ w : Aˣ, (∀ i, U i = w.val * u i) ∧ ∀ j, V j = w.inv * v j := by
  let w := ∑ i, U (x i) * v (y i)
  let r := ∑ i, u (x i) * V (y i)
  have hu (j : ι) : U j = w * u j := by
    dsimp only [w]
    rw [← mul_one (U j),← ht,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he, mul_left_comm, he, mul_assoc, mul_comm (v _)]
  have hv (j : κ) : V j = r * v j := by
    dsimp only [r]
    rw [← mul_one (V j),← ht,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he, mul_left_comm, ← mul_assoc, he,mul_right_comm]
  have hr : w * r = 1 := by
    dsimp only [r]
    rw [Finset.mul_sum]
    simpa only [← mul_assoc,← hu,he] using ht
  exact ⟨⟨w,r,hr,(mul_comm _ _).trans hr⟩,hu,hv⟩

theorem cancel_frame {a b : A} (ht : ∑ i, u (x i) * v (y i) = 1)
    (he : ∀ i, a * u i = b * u i) : a = b := by
  rw [← mul_one a,← mul_one b,← ht,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,← mul_assoc,he]

theorem contract_unit [IsDomain A] (d : A →+* A[X]) (hd : ∀ a, (d a).eval 1 = a)
    {a : A} (ha : IsUnit a) : (d a).eval 0 = a := by
  obtain ⟨b,_,hb⟩ := Polynomial.isUnit_iff.mp (ha.map d)
  exact (show (d a).eval 0 = (d a).eval 1 by rw [← hb,eval_C,eval_C]).trans (hd a)

end PhaseTwo.ManuscriptPicard.Unipotent
