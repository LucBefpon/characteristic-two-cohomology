import PhaseTwo.OrbitFieldGradedLocalSquareBasis

/-! # Nilradicals commute with every extension after adjoining square roots -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
variable [CharP K 2]

theorem nil_map_le {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) :
    (nilradical R).map j ≤ nilradical S :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx => mem_nilradical.mpr ((mem_nilradical.mp hx).map j)

/-- Nilpotents over any further field come from nilpotents over the
square-root field, provided squaring kills the geometric nilpotents. -/
theorem nil_roots (hr : SquareField.HasRoots (Set.univ : Set K) E)
    (hd : ∀ y : E, ∃ c : K, y^2 = algebraMap K E c)
    (hn : ∀ x : L ⊗[K] A, IsNilpotent x → x^2 = 0) :
    (nilradical (E ⊗[K] A)).map (up K E L A) = nilradical (L ⊗[K] A) := by
  refine le_antisymm (nil_map_le _) ?_
  intro x hx
  let b := Scalar.basis E L
  let w := up_extends (K := K) (E := E) (L := L) (A := A)
  let y (k : Scalar.Idx E L) := w.part (b.coord k) x
  choose a ha using (fun k => ground_square hd (y k))
  obtain ⟨s,hs⟩ := w.expand x
  change ∑ k ∈ s, b k • up K E L A (y k) = x at hs
  have hv : (∑ k ∈ s, (b k)^2 • Scalar.incl K L A (a k)) = 0 := by
    let z := Local.squareHom (twice K (1:L ⊗[K] A))
    have hh : z x = 0 := hn x (mem_nilradical.mp hx)
    rw [← hs,map_sum] at hh
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hh
    change _ = (b k • up K E L A (y k))^2
    rw [Algebra.smul_def,Algebra.smul_def,mul_pow,map_pow (algebraMap L _),← map_pow (up K E L A),ha,up_one]
    rfl
  rw [← hs]
  refine Ideal.sum_mem _ fun i hi => ?_
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  apply Ideal.mem_map_of_mem
  obtain ⟨u,hu,hu'⟩ := square_coord hr i
  have hz := congrArg ((Scalar.Extends.original K L A).part u) hv
  change u ((b i)^2) = 1 at hu
  rw [map_sum,Finset.sum_eq_single_of_mem i hi,
    (Scalar.Extends.original K L A).part_smul,hu,one_smul,map_zero] at hz
  · exact mem_nilradical.mpr ⟨2,by rw [ha,hz,TensorProduct.tmul_zero]⟩
  intro k _ hk
  rw [(Scalar.Extends.original K L A).part_smul,show u ((b k)^2) = 0 from hu' k hk,zero_smul]

theorem nil_separable [Algebra.IsSeparable K L] {C : Type} [CommRing C] [Algebra L C]
    {j : A →+* C} (w : Scalar.Extends K L j) : (nilradical A).map j = nilradical C := by
  have ht := (OrbitFieldSplit.square_independent K L).map_radical w (⊥ : Ideal A)
  rw [Ideal.map_bot] at ht
  exact ht

end
end PhaseTwo.OrbitFieldGradedLocal
