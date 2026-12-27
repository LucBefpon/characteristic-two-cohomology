import PhaseTwo.ManuscriptEarlyKoszulChainHomotopy

/-! # Independence of graded Tor support from the chosen resolution -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B : Type} [Field K] [CommRing B] {H : ℤ → B → Prop}

namespace Resolution
variable {ε : B →+* K} {P Q : Resolution ε H} {n : ℕ}

variable [Algebra K B] (L : Grading (algebraMap K B) H)
  (hε : ∀ b, ε b = 0 ↔ L.proj 0 b = 0)

include L in
theorem Carries.boundary {s : P.freeTerm n →ₗ[B] Q.freeTerm n} (h : Carries P Q n s)
    {x} (hx : x ∈ LinearMap.range (P.reduced n)) :
    reduce ε s x ∈ LinearMap.range (Q.reduced n) := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨t,_,he⟩ := h.next L
  have hs : (Q.diff n).comp t = s.comp (P.diff n) := LinearMap.ext he
  refine ⟨reduce ε t y,?_⟩
  rw [← Q.reduce_diff,← LinearMap.comp_apply,← reduce_comp,hs,
    reduce_comp,LinearMap.comp_apply,P.reduce_diff]

include hε in
theorem Carries.pure {s : P.freeTerm n →ₗ[B] Q.freeTerm n} (h : Carries P Q n s)
    {x : (P.term n).idx → K} {p : ℤ} (hp : ∀ i, x i ≠ 0 → (P.term n).wt i = p) :
    ∀ j, reduce ε s x j ≠ 0 → (Q.term n).wt j = p := by
  intro j hj
  by_contra hne
  apply hj
  rw [reduce,action_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hx : x i = 0
  · rw [hx,smul_zero]
  have hu : ε (s (Pi.single i 1) j) = 0 := by
    apply (hε _).mpr
    rw [L.on_pure (h.graded i j),hp _ hx]
    exact ite_eq_right (by omega)
  rw [hu,zero_smul]

include hε in
theorem transport (P Q : Resolution ε H) {p : ℤ} (h : P.Supported n p) : Q.Supported n p := by
  obtain ⟨x,hx,hp,hn⟩ := h
  obtain ⟨D⟩ := compare L P Q n
  refine ⟨_,D.cycles x hx,D.forward.pure L hε hp,?_⟩
  intro hh
  have hi := D.backward.boundary L hh
  have hz := D.homology x hx
  exact hn ((Submodule.sub_mem_iff_left _ hi).mp ⟨_,hz⟩)

omit [Algebra K B] in
theorem Supported.weight {p : ℤ} (h : P.Supported n p) : ∃ i, (P.term n).wt i = p := by
  obtain ⟨x,_,hp,hn⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp
    (show x ≠ 0 from fun he => hn (he.symm ▸ Submodule.zero_mem _))
  exact ⟨i,hp i hi⟩

end Resolution

end
end PhaseTwo.Manuscript.Koszul
