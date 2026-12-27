import CanonicalOrbitTangent

/-!
# A coefficient calculation for the symbol of a Frobenius-linear map

Write J for the iterated commutator of the squared map, evaluated at 1.
Applying C to J times a square-free monomial picks out precisely the full
set of slots. This calculation does not require smoothness or a choice
of coordinates, and includes the empty tuple.
-/
noncomputable section
namespace EveCartier
open CanonicalOrbit.Commutator CharTwo.Vertex.FRegular
open scoped Classical
set_option autoImplicit false
variable {R ι : Type} [CommRing R] [CharP R 2] {C : R →+ R}

private theorem flip (a b : R) : a - b = b - a := by
  apply sub_eq_zero.mp
  calc
    _ = 2 * (a - b) := by ring
    _ = 0 := by rw [show (2 : R) = 0 from CharP.cast_eq_zero R 2,zero_mul]

private theorem adjoint (h : FLinear 1 C) (l : List R) (a b : R) :
    C (iter (squared C) l a * b) = C (iter (squared C) l b * a) := by
  induction l generalizing a b with
  | nil =>
    change C ((C a)^2 * b) = C ((C b)^2 * a)
    rw [h.square,h.square,mul_comm]
  | cons u l ih =>
    rw [iter_cons,delta_apply,delta_apply,sub_mul,sub_mul,map_sub,map_sub,
      mul_assoc u,mul_left_comm u,mul_assoc u,mul_left_comm u,ih (u*a) b,ih a (u*b),flip]

private theorem diagonal (h : FLinear 1 C) (l : List R) (u a : R) :
    C (delta u (iter (squared C) l) a * a) = 0 := by
  rw [delta_apply,sub_mul,map_sub,mul_assoc u,mul_left_comm u,adjoint h l (u*a) a,sub_self]

private theorem coefficient_aux (h : FLinear 1 C) (x : ι → R)
    (s I : Finset ι) (hs : I ⊆ s) (a : R) :
    C (iter (squared C) (dirs s x) a * ((∏ i ∈ I, x i) * a)) =
      if I = s then iter (squared C) (dirs s x) a else 0 := by
  induction I using Finset.induction_on generalizing s a with
  | empty =>
    rw [Finset.prod_empty,one_mul]
    by_cases he : ∅ = s
    · subst s
      rw [ite_eq_left rfl,dirs,Finset.toList_empty,List.map_nil]
      change C ((C a)^2 * a) = (C a)^2
      rw [h.square,sq]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Ne.symm he)
    rw [ite_eq_right he,take_slot _ _ hi,diagonal h]
  | @insert i I hi ih =>
    have his : i ∈ s := hs (Finset.mem_insert_self _ _)
    have ht : I ⊆ s.erase i := fun j hj => Finset.mem_erase.mpr
      ⟨fun hji => hi (hji ▸ hj),hs (Finset.mem_insert_of_mem hj)⟩
    have eq : insert i I = s ↔ I = s.erase i := by
      constructor
      · intro h
        rw [← h,Finset.erase_insert hi]
      · intro h
        rw [h,Finset.insert_erase his]
    have scale (b : R) :
        C ((x i * b) * ((x i * ∏ j ∈ I, x j) * a)) =
          x i * C (b * ((∏ j ∈ I, x j) * a)) := by
      rw [← h.square]
      congr 1
      ring
    rw [Finset.prod_insert hi,take_slot _ _ his,delta_apply,sub_mul,map_sub,scale,
      mul_assoc (x i) (∏ j ∈ I, x j) a,mul_left_comm (x i) (∏ j ∈ I, x j) a,
      ih _ ht (x i*a),ih _ ht a,if_congr eq rfl rfl]
    split
    · rfl
    · rw [mul_zero,sub_zero]

/-- C(J·a²·xᴵ) is zero unless all coordinates occur. -/
theorem coefficient (h : FLinear 1 C) {n : ℕ} (x : Fin n → R) (I : Finset (Fin n)) (a : R) :
    C (symbol (squared C) n x * (a^2 * ∏ i ∈ I, x i)) =
      if I = Finset.univ then a * symbol (squared C) n x else 0 := by
  have he := coefficient_aux h x Finset.univ I (Finset.subset_univ _) 1
  rw [mul_one] at he
  rw [symbol,mul_left_comm,h.square,he,mul_ite,mul_zero]
  by_cases hI : I = Finset.univ <;> simp only [hI,↓reduceIte]

#print axioms coefficient
end EveCartier
end
