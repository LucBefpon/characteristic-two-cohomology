import PhaseTwo.ParityLeviCell

/-!
# Cutting a representation by a cocharacter

The cutoff retains the entire boundary height, so equal heights among
different weights cause no ambiguity. Only the adjoint representation
needs a regular cocharacter.
-/
namespace PhaseTwo.Parity.Levi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Symbol
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {M : AffineGroup K B}
    {ι : M.Hom G} {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}

variable {V : Type} [AddCommGroup V] [Module K V] [Infinite K]
    {π : Action K (G.Point K) V} (s : T.testWeights.Split π)
    {i j : CharTwo.Lattice r} {x : V} {m : G.Point K}

theorem central_weight (hm : m ∈ T.central ⊤) (hx : x ∈ T.testWeights.eig π i) :
    π m x ∈ T.testWeights.eig π i := by
  apply T.test_eig_iff.mpr
  intro t
  have h := Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hm) (T.τ t) ⟨t,rfl⟩
  rw [← mul_apply_eq_comp,← map_mul,h,map_mul,mul_apply_eq_comp,T.test_eig_iff.mp hx,map_smul]

theorem central_projection (hm : m ∈ T.central ⊤) (j : CharTwo.Lattice r) (x : V) :
    π m (s.proj j x) = s.proj j (π m x) := by
  apply s.natural s (π m) _ j x
  intro t ht y
  have h := Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hm) t ht
  rw [← mul_apply_eq_comp,← map_mul,← h,map_mul,mul_apply_eq_comp]

theorem projections_ext {x y : V} (h : ∀ j, s.proj j x = s.proj j y) : x = y :=
  sub_eq_zero.mp (s.zero_of_proj fun j => by rw [map_sub,h,sub_self])

variable [Module.Finite K V]

def high (η i : CharTwo.Lattice r) : Module.End K V :=
  ∑ j ∈ (T.indices_finite s).choose.filter (fun j => i.pair η ≤ j.pair η), s.proj j

theorem high_projection (η i j : CharTwo.Lattice r) (x : V) :
    s.proj j (high s η i x) = if i.pair η ≤ j.pair η then s.proj j x else 0 := by
  classical
  rw [high,LinearMap.sum_apply,map_sum]
  split
  · next hj =>
    rw [Finset.sum_eq_single j]
    · exact s.proj_same (s.weight_proj j x)
    · intro k _ hkj
      exact s.proj_other (Ne.symm hkj) (s.weight_proj _ _)
    · intro hn
      rw [s.proj_same (s.weight_proj j x)]
      by_contra hz
      exact hn (Finset.mem_filter.mpr ⟨(T.indices_finite s).choose_spec j x hz,hj⟩)
  · next hn =>
    refine Finset.sum_eq_zero fun k hk => s.proj_other ?_ (s.weight_proj _ _)
    rintro rfl
    exact hn (Finset.mem_filter.mp hk).2

theorem high_high (η i : CharTwo.Lattice r) (x : V) :
    high s η i (high s η i x) = high s η i x := by
  apply projections_ext s
  intro j
  rw [high_projection,high_projection]
  split <;> rfl

theorem high_central (η i : CharTwo.Lattice r) (hm : m ∈ T.central ⊤) (x : V) :
    high s η i (π m x) = π m (high s η i x) := by
  apply projections_ext s
  intro j
  rw [high_projection,← central_projection s hm,← central_projection s hm,high_projection]
  split
  · rfl
  · rw [map_zero]

theorem high_weight (η : CharTwo.Lattice r) (hx : x ∈ T.testWeights.eig π i) :
    high s η i x = x := by
  apply projections_ext s
  intro j
  rw [high_projection]
  split
  · rfl
  · next hn => exact (s.proj_other (show j ≠ i from fun e => hn (by rw [e])) hx).symm

variable (reg : RegularCoefficients π) {l u : G.Point K}
include reg

theorem high_raising (hu : u ∈ T.rising η) (hx : x ∈ T.testWeights.eig π i) :
    high s η i (π u x) = π u x ∧ s.proj i (π u x) = x := by
  have hv (j) (hj : CharTwo.Lattice.pair j η ≤ i.pair η) :
      s.proj j (π u x) = s.proj j x :=
    sub_eq_zero.mp (by rw [← map_sub]; exact T.rising_strict s reg hu hx hj)
  refine ⟨projections_ext s fun j => ?_,(hv i le_rfl).trans (s.proj_same hx)⟩
  rw [high_projection]
  split
  · rfl
  · next hn =>
    rw [hv j (le_of_not_ge hn),s.proj_other (show j ≠ i from fun e => hn (by rw [e])) hx]

theorem high_lowering (hl : l ∈ T.rising (-η)) (hx : x ∈ T.testWeights.eig π i) :
    high s η i (π l x) = x := by
  apply projections_ext s
  intro j
  rw [high_projection]
  split
  · next hj =>
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply T.rising_strict s reg hl hx
    rw [Torus.reverse_pair,Torus.reverse_pair]
    exact neg_le_neg hj
  · next hn => exact (s.proj_other (show j ≠ i from fun e => hn (by rw [e])) hx).symm

end
end PhaseTwo.Parity.Levi
