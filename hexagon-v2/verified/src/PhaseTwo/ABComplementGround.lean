import PhaseTwo.ABComplementScheme

/-! # Constant cocharacter tests over arbitrary coefficient rings -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep


def GroundFixed (T : G.Torus r) (η : Lattice r) (w : G.Point R) : Prop :=
  ∀ z : Kˣ, w * base R (loop T η z) = base R (loop T η z) * w

theorem ground_iff : GroundFixed T η x ↔ Fixed T η x := by
  exact forall_congr' fun _ => eq_comm

theorem base_fixed (h : Fixed T η x) (R : Type) [CommRing R] [Algebra K R] :
    GroundFixed T η (base R x) := fun z => by
  rw [← base_mul,← base_mul,h z]

variable [Infinite K]

/-- No finite generation is needed in this test. A nonzero vector over
an arbitrary test algebra is still separated by nonzero field scalars. -/
theorem fixed_eval_iff (T : G.Torus r) (t : TorusPoints K r) (w : G.Point R) :
    w * base R (T.τ t) = base R (T.τ t) * w ↔
      ∀ i : Lattice r, ∀ a ∈ T.testWeights.eig G.diagonal i,
        w.eval a ≠ 0 → character i t = 1 := by
  have he {i : Lattice r} {a : A} (h : a ∈ T.testWeights.eig G.diagonal i) :
      ((conjugate (T.τ t)).point w).eval a = (character i t : K) • w.eval a := by
    rw [Hom.point_eval,← G.diagonal_apply,T.test_eig_iff.mp h t,map_smul]
  rw [← inv_mul_eq_iff_eq_mul,← mul_assoc,← conjugate_point]
  constructor
  · intro h i a ha hne
    have eq := he ha
    rw [h] at eq
    have hz : ((character i t : K) - 1) • w.eval a = 0 := by
      rw [sub_smul,one_smul,← eq,sub_self]
    exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne))
  intro h
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨S,v,hv,_,eq⟩ := T.diagonal_split a
  rw [← eq,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he (hv i)]
  by_cases hz : w.eval (v i) = 0
  · rw [hz,smul_zero]
  rw [h _ _ (hv i) hz,Units.val_one,one_smul]

theorem ground_torus (T : G.Torus r) (η : Lattice r) :
    ∃ (s : ℕ) (D : G.Torus s), ∀ {R : Type} [CommRing R] [Algebra K R] (w : G.Point R),
      TorusCommutes D w ↔ GroundFixed T η w := by
  obtain ⟨s,π,hπ,he⟩ := pairing_quotient η
  refine ⟨s,subtorus T hπ,?_⟩
  intro R _ _ w
  constructor
  · intro h z
    apply (fixed_eval_iff T (cocharacter η z) w).mpr
    intro i a ha hz
    have hi (t : TorusPoints K s) : character (π i) t = 1 := by
      rw [← character_pull]
      exact (fixed_eval_iff T _ w).mp (h t) i a ha hz
    have h0 : π i = 0 := by
      by_contra hn
      obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
      exact ht ((hi t).trans (character_zero t).symm)
    rw [character_pair,(he i).mp h0,zpow_zero]
  intro h t
  rw [subtorus_at,fixed_eval_iff]
  intro i a ha hz
  have hi : pair i η = 0 := Lattice.powers_separate (K := K) fun z => by
    rw [← character_pair]
    exact (fixed_eval_iff T _ w).mp (h z) i a ha hz
  rw [character_pull,(he i).mpr hi,character_zero]

end
end PhaseTwo.ABComplement
