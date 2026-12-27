import PhaseTwo.UpperFieldAssemble
import CharTwo.SymbolIndexRetraction

/-! # Homogeneous equations for a contracting subgroup -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {K A R S : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
variable (η : Lattice r) {i j : Lattice r} {a b : A}

def positiveIdeal : Ideal A :=
  Ideal.span {x | ∃ i, x ∈ eig T i ∧ 0 ≤ pair i η ∧ G.ε x = 0}

theorem counit_zero (ha : a ∈ eig T i) (hi : i ≠ 0) : G.ε a = 0 := by
  have he := T.vanishes_on_torus hi ha 1
  rwa [map_one,Point.one_eval,Algebra.algebraMap_self_apply] at he

theorem difference_mem (ha : a ∈ eig T i) (hi : 0 ≤ pair i η) :
    a - algebraMap K A (G.ε a) ∈ positiveIdeal T η := by
  apply Ideal.subset_span
  refine ⟨i,?_,hi,?_⟩
  · by_cases hz : i = 0
    · subst i
      exact (eig T 0).sub_mem ha (eig_scalar T _)
    rw [counit_zero T ha hz,map_zero,sub_zero]
    exact ha
  rw [map_sub,G.ε.commutes,Algebra.algebraMap_self_apply,sub_self]

theorem ideal_test (x : A →ₐ[K] S) :
    positiveIdeal T η ≤ RingHom.ker x.toRingHom ↔
      ∀ i a, a ∈ eig T i → 0 ≤ pair i η → x a = algebraMap K S (G.ε a) := by
  constructor
  · intro h i a ha hi
    have he : x (a - algebraMap K A (G.ε a)) = 0 := h (difference_mem T η ha hi)
    rwa [map_sub,x.commutes,sub_eq_zero] at he
  intro h
  apply Ideal.span_le.mpr
  rintro a ⟨i,ha,hi,h0⟩
  change x a = 0
  rw [h i a ha hi,h0,map_zero]

theorem points_ideal (x : G.Point K) :
    positiveIdeal T η ≤ RingHom.ker x.eval.toRingHom ↔ x ∈ T.rising η := by
  rw [ideal_test,T.rising_test]
  simp only [Algebra.algebraMap_self_apply]

theorem negative_vanish (x : A →ₐ[K] S) (hx : positiveIdeal T η ≤ RingHom.ker x.toRingHom)
    (ha : a ∈ eig T i) (hi : 0 < pair i η) : x a = 0 := by
  have hn : i ≠ 0 := by
    rintro rfl
    rw [zero_pair] at hi
    exact lt_irrefl _ hi
  exact hx (Ideal.subset_span ⟨i,ha,hi.le,counit_zero T ha hn⟩)

end PhaseTwo.UpperField
