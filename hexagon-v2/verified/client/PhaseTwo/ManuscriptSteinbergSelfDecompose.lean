import PhaseTwo.ManuscriptSteinbergSelfParts
import PhaseTwo.ManuscriptSteinbergSelfTriangular

/-! # Solvability and factorization of the connected centralizer -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

variable {K A V H : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} [Group H] [IsAlgClosed K] {r p k : ℕ}

theorem central_power_solvable [Fact p.Prime] [CharP K p] [Module.Finite K V]
    {π : Symbol.Action K H V} (hi : Function.Injective π)
    (hc : ∀ g : H, g ^ (p^k : ℕ) ∈ Subgroup.center H) : Group.IsSolvable H := by
  let ρ := (matrixSpan_stable π).restrict
  have hu (g : H) : ρ g ^ (p^k : ℕ) = 1 := by
    rw [← map_pow]
    exact matrixSpan_center (hc g)
  obtain ⟨W,h⟩ := unipotent_chain hu
  let n := Module.finrank K (matrixSpan π)
  have hz : Subgroup.derivedSeries H n ≤ Subgroup.center H := by
    intro g hg
    apply center_of_matrixSpan hi
    apply LinearMap.ext
    intro v
    have he := h.derived n hg 0 v (by rw [h.start];exact Submodule.mem_top)
    rw [zero_add,h.finish,Submodule.mem_bot,sub_eq_zero] at he
    exact he
  refine ⟨n+1,bot_unique (Subgroup.commutator_le.mpr fun g hg b _ => ?_)⟩
  rw [Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp (hz hg) b).symm

theorem decompose [Algebra.FiniteType K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (T : G.Torus r) (h : T.Maximal) (sep : G.separating) :
    G.SolvableConnected (T.central ⊤) ∧
    G.Connected {x | x ∈ T.central ⊤ ∧ Power p x} ∧
      ∀ x ∈ T.central ⊤, ∃ t ∈ T.τ.range, ∃ u ∈ T.central ⊤, Power p u ∧ x = t*u := by
  let X := T.central ⊤
  have hz := T.central_commutes ⊤
  have hc := T.central_connected ⊤
  have ht := T.le_central (H := ⊤) le_top
  obtain ⟨M,hM,hm⟩ := power p T h sep
  obtain ⟨k,hk⟩ := p_power T hc hz p ⟨M,hM,fun x hx => hm x (hz hx)⟩
  have hcl : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  refine ⟨⟨T.central_closed hcl,hc,?_⟩,parts_connected T hz ht hk hc,?_⟩
  · obtain ⟨W,ρ,hW,_,hi⟩ := G.finite_faithful
    apply central_power_solvable (π := ρ.comp X.subtype) (k := k) (p := p)
      (hi.comp Subtype.val_injective)
    intro x
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext
      (Subgroup.mem_centralizer_iff.mp (hz y.property) _ (hk _ x.property)).symm
  · intro x hx
    obtain ⟨t,ht',_,hu⟩ := parts T hz ht hk x hx
    exact ⟨t,ht',_,hu.1,hu.2,(mul_inv_cancel_left _ _).symm⟩

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
