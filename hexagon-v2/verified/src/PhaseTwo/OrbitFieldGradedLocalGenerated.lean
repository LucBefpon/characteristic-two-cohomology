import PhaseTwo.OrbitFieldGradedLocalIso

/-! # Degree one generates the full tangent algebra at a rational mark -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


variable (q : A →ₐ[K] K)

theorem term_generated (P : Subalgebra K (Tangent (RingHom.ker q)))
    (hs : ∀ x ∈ piece K (RingHom.ker q) 1, x ∈ P)
    (r : ℕ) (a : A) (ha : a ∈ adic (RingHom.ker q) r) :
    term (adic (RingHom.ker q)) r a ha ∈ P := by
  induction r generalizing a with
  | zero =>
    have he : term (adic (RingHom.ker q)) 0 a ha =
        algebraMap K (Tangent (RingHom.ker q)) (q a) := by
      rw [gr_algebraMap,term_eq_iff,adic,pow_one,RingHom.mem_ker,map_sub,
        AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    exact he.symm ▸ P.algebraMap_mem (q a)
  | succ r ih =>
    have hm : a ∈ (RingHom.ker q)^r * (RingHom.ker q)^1 := by
      rw [← pow_add]
      exact ha
    suffices ∃ h : a ∈ adic (RingHom.ker q) (r+1), term (adic (RingHom.ker q)) (r+1) a h ∈ P from
      this.choose_spec
    refine Submodule.mul_induction_on hm ?_ ?_
    · intro b hb c hc
      have hh : term (adic (RingHom.ker q)) 1 c hc ∈ P :=
        hs _ (mem_piece.mpr ⟨c,hc,rfl⟩)
      have ht := P.mul_mem (ih b hb) hh
      rw [term_mul] at ht
      exact ⟨_,ht⟩
    rintro b c ⟨_,hb⟩ ⟨_,hc⟩
    have ht := P.add_mem hb hc
    rw [term_add] at ht
    exact ⟨_,ht⟩

theorem generated (P : Subalgebra K (Tangent (RingHom.ker q)))
    (hs : ∀ x ∈ piece K (RingHom.ker q) 1, x ∈ P) : P = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using gr_induction _ with
  | zero => exact P.zero_mem
  | add _ _ hu hv => exact P.add_mem hu hv
  | hom n a ha => exact term_generated q P hs n a ha

end
end PhaseTwo.OrbitFieldGradedLocal
