import CharTwo.FamilyGeneration
import CharTwo.FamilyQuotient
import CharTwo.Finite

/-!
# Finite generation of the relative homology algebra

Apply the orbit polynomial argument to the involution of the extended
Rees ring. The algebra of cycles consists exactly of the fixed Laurent
polynomials. Its quotient maps onto the extended Rees algebra of the
Tate filtration.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]

open AddMonoidAlgebra

theorem finite_adic [Algebra.FiniteType K R] (m : Ideal R) :
    Algebra.FiniteType K (Rees K (adic m)) := by
  classical
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := R)
  obtain ⟨I,hI⟩ := Ideal.fg_of_isNoetherianRing m
  have mem (x : ↥I) : x.val ∈ m ^ 1 := by
    rw [pow_one,← hI]
    exact Submodule.subset_span x.prop
  let el := fun x : ↥I => liftTerm K (adic m) 1 x.val (mem x)
  let B := insert (t K (adic m)) ((constant K (adic m) '' (S : Set R)) ∪ Set.range el)
  let L := Algebra.adjoin K B
  have hle : Algebra.adjoin K (S : Set R) ≤ L.comap (constant K (adic m)) := by
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨x,hx,rfl⟩))
  have hc : ∀ x, constant K (adic m) x ∈ L :=
    fun x => hle (by rw [hS]; trivial)
  have ht : t K (adic m) ∈ L := Algebra.subset_adjoin (Set.mem_insert _ _)
  let U := L.map (Rees K (adic m)).val
  have c : ∀ x, single 0 x ∈ U := fun x => ⟨_,hc x,rfl⟩
  have he : m ≤ row U c 1 := by
    rw [← hI]
    apply Submodule.span_le.mpr
    intro x hx
    exact ⟨el ⟨x,hx⟩,Algebra.subset_adjoin
      (Set.mem_insert_of_mem _ (Or.inr ⟨⟨x,hx⟩,rfl⟩)),rfl⟩
  exact ⟨Subalgebra.fg_def.mpr ⟨B,((S.finite_toSet.image _).union (Set.finite_range el)).insert _,
    generated m L hc ht (fun _ hx => he hx)⟩⟩

end
end CharTwo.Family
namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)


variable [CharP A 2] [Algebra.FiniteType K A]

theorem cycles_finite :
    Algebra.FiniteType K ((h.periodic K).cycles.restrictScalars K) := by
  let := finite_adic K m
  refine finiteType_of_pairs _ (h.involution K) ?_ ?_
  · intro x
    change x + h.involution K x ∈ (h.periodic K).cycles
    apply (h.operator_zero_iff K _).mpr
    rw [map_add,h.involution_sq K,add_comm]
  · intro x
    change x * h.involution K x ∈ (h.periodic K).cycles
    apply (h.operator_zero_iff K _).mpr
    rw [map_mul,h.involution_sq K,mul_comm]

include h in
theorem finite_tate : Algebra.FiniteType K (Rees K (F s m)) := by
  let : Algebra.FiniteType K (h.periodic K).cycles := h.cycles_finite K
  exact Algebra.FiniteType.of_surjective ((h.readCycles K).restrictScalars K) (h.readCycles_onto K)

end
end CharTwo.Symbol.Tangent
