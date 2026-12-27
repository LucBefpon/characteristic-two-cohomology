import PhaseTwo.ManuscriptLateRootLift

/-! # Proposition 12.1, square-root closure on the family of Gram matrices -/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {w v : Word n} {t j : ℕ}
variable [CharP K 2] [IsAlgClosed K] {d : ℕ}

theorem root_step (y : Family n K) (l k : ℕ) (h : (words n d).sup height < k+l)
    (hc : y^2 ∈ capped K n r d) (hk : ∀ j < k, (y^2).coeff j = 0) :
    y ∈ (frameMap K n r).range := by
  classical
  induction l using Nat.strong_induction_on generalizing k y with
  | ind l ih =>
    obtain ⟨g,hg,hf⟩ := hc
    by_cases hne : g = 0
    · rw [hne,map_zero] at hf
      rw [eq_zero_of_pow_eq_zero hf.symm]
      exact zero_mem _
    obtain ⟨x,hx,hmin⟩ := exists_min_image g.support (fun x => height x.val)
      (Finsupp.support_nonempty_iff.mpr hne)
    let m := height x.val
    have hm : m ≤ (words n d).sup height :=
      le_sup (f := height) (mem_words x.val _ (x.property.legal.bounded.trans
        (hg x (Finsupp.mem_support_iff.mp hx))))
    have hk' : k ≤ m := by
      by_contra! hlt
      have e := hk m hlt
      rw [← hf,Pf.init_coeff (sumAt_initial hmin)] at e
      have he := atOrder_coeff hx (rfl : height x.val = m)
      rw [e,AddMonoidAlgebra.coeff_zero] at he
      exact Finsupp.mem_support_iff.mp hx he.symm
    obtain ⟨z,hz,hb,he⟩ := lift_sum y hf hmin hg
    have hcap : (y+z)^2 ∈ capped K n r d := by
      rw [CharTwo.add_sq,← hf]
      exact (capped K n r d).add_mem ⟨g,hg,rfl⟩ hb
    have hy := ih (l-1) (by omega) (y+z) (m+1) (by omega) hcap he
    have hsum := (frameMap K n r).range.add_mem hy hz
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at hsum
    exact hsum

theorem root_closed (y : Family n K) (h : y^2 ∈ (frameMap K n r).range) :
    y ∈ (frameMap K n r).range := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,hd⟩ := exists_bound a
  change frameMap K n r a = y^2 at ha
  rw [ha] at hd
  exact root_step y ((words n d).sup height + 1) 0 (by omega) hd (fun _ h => by omega)

end
end PhaseTwo.ManuscriptLate.Minors
