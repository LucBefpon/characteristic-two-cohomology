import PhaseTwo.MultiplicityLocalJets
import CharTwo.LocalOrders

/-! # An adic criterion for the pointed étale property in Proposition 4.3 -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Dense image and reflection of high orders together imply lifting on
all test algebras with nilpotent augmentation ideal. -/
theorem jet_of_adic {f : A →ₐ[K] B} {y : B →ₐ[K] K}
    (approx : ∀ n : ℕ, ∀ b, ∃ a, f a - b ∈ (RingHom.ker y)^n)
    (reflect : ∀ n : ℕ, ∃ m : ℕ, ∀ a, f a ∈ (RingHom.ker y)^m →
      a ∈ (RingHom.ker (y.comp f))^n) : JetAt f y := by
  intro T _ _ z hz g hg
  obtain ⟨q,hq⟩ := hz
  obtain ⟨m,hm⟩ := reflect q
  let r := q + m
  let p := (jet y r).comp f
  have hs : Function.Surjective p := by
    intro t
    obtain ⟨b,rfl⟩ := jet_surj y r t
    obtain ⟨a,ha⟩ := approx (r+1) b
    exact ⟨a,(jet_eq _ _ _ _).mpr ha⟩
  have hk : RingHom.ker p ≤ RingHom.ker g := by
    intro a ha
    have hf : f a ∈ (RingHom.ker y)^(r+1) := (jet_eq_zero _ _ _).mp ha
    have he := preserves_power hg q (hm a (Ideal.pow_le_pow_right (by unfold r; omega : m ≤ r+1) hf))
    rw [hq] at he
    exact (Ideal.mem_bot.mp he : g a = 0)
  let b := AlgHom.liftOfSurjective p hs g hk
  have hb : b.comp p = g := AlgHom.liftOfSurjective_comp _ _ _ _
  have hz' : z.comp b = residue y r := by
    apply AlgHom.ext
    intro t
    obtain ⟨a,rfl⟩ := hs t
    change (z.comp (b.comp p)) a = (y.comp f) a
    rw [hb,hg]
  refine ⟨b.comp (jet y r),⟨by rw [← AlgHom.comp_assoc,hz',residue_comp],hb⟩,?_⟩
  rintro l ⟨hl,hlf⟩
  apply AlgHom.ext
  intro c
  obtain ⟨a,ha⟩ := approx (r+1) c
  have h := preserves_power hl (r+1) ha
  have hzq : (RingHom.ker z)^(r+1) ≤ ⊥ :=
    (Ideal.pow_le_pow_right (by unfold r; omega : q ≤ r+1)).trans (by rw [hq]; exact le_rfl)
  have hl' : l (f a) = l c := sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.mem_bot.mp (hzq h))
  rw [← hl',AlgHom.comp_apply,← (jet_eq y r _ _).mpr ha]
  exact DFunLike.congr_fun (hlf.trans hb.symm) a

end
end PhaseTwo.Manuscript.Local
