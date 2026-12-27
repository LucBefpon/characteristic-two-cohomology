import PhaseTwo.ManuscriptEarlyKoszulMultisection

/-! # A filtered model of the section ring -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

/-- A graded algebra whose height-graded algebra is the given multisection
ring. The last condition asks for lifts in the prescribed internal degree. -/
structure Filtered (R : RingParts K A I) (B : Type) [CommRing B] [Algebra K B]
    (H : ℤ → B → Prop) where
  grading : Grading (algebraMap K B) H
  W : Increasing K B
  bottom : W.space (-1) = ⊥
  h : D I →+ ℤ
  degree : D I →+ ℤ
  hpos {a} : 0 ≤ a → 0 ≤ h a
  positive {a} : 0 ≤ a → a ≠ 0 → 0 < degree a
  image : W.Gr →ₐ[K] AddMonoidAlgebra A (D I)
  inj : Function.Injective image
  mem (z : W.Gr) (a) : (image z).coeff a ∈ R a
  height {m z} : z ∈ W.grade m → ∀ a, (image z).coeff a ≠ 0 → h a = m
  internal {m p} (x : W.space m) : H p x.val →
    ∀ a, (image (W.term m x)).coeff a ≠ 0 → degree a = p
  lift {a u} : u ∈ R a → ∃ x : W.space (h a), H (degree a) x.val ∧
    image (W.term _ x) = single a u

namespace Filtered
variable (Dg : Filtered R B H) {m n p : ℤ} {x y : B} {a : D I}

def symb (m : ℤ) (x : B) : AddMonoidAlgebra A (D I) :=
  if hx : x ∈ Dg.W.space m then Dg.image (Dg.W.term m ⟨x,hx⟩) else 0

theorem symb_eq (hx : x ∈ Dg.W.space m) :
    Dg.symb m x = Dg.image (Dg.W.term m ⟨x,hx⟩) := dite_eq_left hx

theorem symb_zero (m : ℤ) : Dg.symb m 0 = 0 := by
  rw [Dg.symb_eq (Submodule.zero_mem _)]
  exact (congrArg Dg.image (map_zero (Dg.W.term m))).trans (map_zero _)

theorem symb_add (hx : x ∈ Dg.W.space m) (hy : y ∈ Dg.W.space m) :
    Dg.symb m (x+y) = Dg.symb m x + Dg.symb m y := by
  rw [Dg.symb_eq hx,Dg.symb_eq hy,Dg.symb_eq (Submodule.add_mem _ hx hy),
    ← map_add,← map_add]
  rfl

theorem symb_sub (hx : x ∈ Dg.W.space m) (hy : y ∈ Dg.W.space m) :
    Dg.symb m (x-y) = Dg.symb m x - Dg.symb m y := by
  rw [Dg.symb_eq hx,Dg.symb_eq hy,Dg.symb_eq (Submodule.sub_mem _ hx hy),
    ← map_sub,← map_sub]
  rfl

theorem symb_sum {J : Type} (s : Finset J) (v : J → B)
    (hv : ∀ i ∈ s, v i ∈ Dg.W.space m) :
    Dg.symb m (∑ i ∈ s, v i) = ∑ i ∈ s, Dg.symb m (v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,Dg.symb_zero]
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, v j ∈ Dg.W.space m := fun _ hj => hv _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      Dg.symb_add (hv _ (Finset.mem_insert_self _ _)) (Submodule.sum_mem _ h),ih h]

theorem symb_mul (hx : x ∈ Dg.W.space m) (hy : y ∈ Dg.W.space n) (he : m+n = p) :
    Dg.symb p (x*y) = Dg.symb m x * Dg.symb n y := by
  subst p
  rw [Dg.symb_eq hx,Dg.symb_eq hy,Dg.symb_eq (Dg.W.mul hx hy),← map_mul,Dg.W.term_mul]

theorem symb_lower (hx : x ∈ Dg.W.space m) :
    Dg.symb m x = 0 ↔ x ∈ Dg.W.space (m-1) := by
  rw [Dg.symb_eq hx,← Dg.W.term_zero_iff (⟨x,hx⟩ : Dg.W.space m)]
  exact ⟨fun h => Dg.inj (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

theorem symb_coord (hx : x ∈ Dg.W.space m) (hp : H p x)
    (ha : (Dg.symb m x).coeff a ≠ 0) : Dg.h a = m ∧ Dg.degree a = p := by
  rw [Dg.symb_eq hx] at ha
  exact ⟨Dg.height ⟨_,rfl⟩ a ha,Dg.internal _ hp a ha⟩

theorem symb_mem (hx : x ∈ Dg.W.space m) (a : D I) : (Dg.symb m x).coeff a ∈ R a := by
  rw [Dg.symb_eq hx]
  exact Dg.mem _ _

end Filtered

end
end PhaseTwo.Manuscript.Koszul
