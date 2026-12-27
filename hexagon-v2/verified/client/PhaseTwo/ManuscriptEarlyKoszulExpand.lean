import PhaseTwo.ManuscriptEarlyKoszulScalar

/-! # Matrix-valued changes of coefficients -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

abbrev layers (X : Slots I) (J : Type) [Fintype J] : Slots I :=
  ⟨X.idx × J,fun i => X.deg i.1,fun i => X.nn i.1⟩

/-- A matrix representation on each homogeneous piece. Multiplicativity
on pairs of homogeneous elements suffices for all comparisons. -/
structure Expand (S R : RingParts K A I) (J : Type) [Fintype J] where
  mat : A → J → J → A
  mem {a : D I} {x : A} : x ∈ S a → ∀ j k, mat x j k ∈ R a
  zero : ∀ j k, mat 0 j k = 0
  add {a : D I} {x y : A} : x ∈ S a → y ∈ S a →
    ∀ j k, mat (x+y) j k = mat x j k + mat y j k
  mul {a b : D I} {x y : A} : x ∈ S a → y ∈ S b →
    ∀ j k, mat (x*y) j k = ∑ i, mat x j i * mat y i k

namespace Expand
variable (σ : Expand S R J)

def arrow (g : Arrow S X Y) : Arrow R (layers X J) (layers Y J) :=
  ⟨fun i j => σ.mat (g.col i.1 j.1) i.2 j.2,
    fun i => rows_iff.mpr fun j => σ.mem (g.entry i.1 j.1) i.2 j.2⟩

omit [Fintype I] in
theorem col (g : Arrow S X Y) (i : X.idx) (j : Y.idx) (l k : J) :
    (σ.arrow g).col (i,l) (j,k) = σ.mat (g.col i j) l k := rfl

omit [Fintype I] in
theorem sum {L : Type} (s : Finset L) (x : L → A) (hx : ∀ i ∈ s, x i ∈ S a) (j k : J) :
    σ.mat (∑ i ∈ s, x i) j k = ∑ i ∈ s, σ.mat (x i) j k := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,σ.zero]
  | @insert i s hi ih =>
    have h : ∀ t ∈ s, x t ∈ S a := fun t ht => hx t (Finset.mem_insert_of_mem ht)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      σ.add (hx i (Finset.mem_insert_self _ _)) (Submodule.sum_mem _ h),ih h]

omit [Fintype I] in
theorem comp (g : Arrow S Y Z) (f : Arrow S X Y) :
    σ.arrow (g.comp f) = (σ.arrow g).comp (σ.arrow f) := by
  apply Arrow.ext
  rintro ⟨i,j⟩
  funext lk
  obtain ⟨l,k⟩ := lk
  rw [col,Arrow.comp_col,Arrow.apply,Arrow.comp_col,Arrow.apply]
  change σ.mat _ j k = ∑ t : Y.idx × J, σ.mat (g.col t.1 l) t.2 k * σ.mat (f.col i t.1) j t.2
  simp only [smul_eq_mul]
  rw [σ.sum _ _ (a := X.deg i - Z.deg l) (fun m _ =>
    RingParts.mul_at (g.entry m l) (f.entry i m) (by abel)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm,σ.mul (f.entry i m) (g.entry m l)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype I] in
theorem arrow_zero (X Y : Slots I) :
    σ.arrow (Arrow.zero S X Y) = Arrow.zero R (layers X J) (layers Y J) :=
  Arrow.ext fun _ => funext fun _ => σ.zero _ _

end Expand

end
end PhaseTwo.Manuscript.Koszul
