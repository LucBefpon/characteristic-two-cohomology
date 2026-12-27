import Char2AtlasSectionRing

/-!
Even before finite generation, a single basic open trivializing the
line bundle puts the whole section ring in an affine domain. The exponent
clearing a coefficient can depend on the degree and the section.
-/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas Polynomial
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {T : Subalgebra K E} [Algebra.FiniteType K T]
    (c : Affine L T) (M : CartierData L)

include c in
theorem affine_ambient :
    ∃ B : Subalgebra K E[X], Algebra.FiniteType K B ∧ M.sectionRing ≤ B := by
  obtain ⟨U, hu, r, hr⟩ := M.frame_at (c.pt ⊥)
  obtain ⟨b, hb, hu'⟩ := c.smaller hu
  have hn : (b : E) ≠ 0 := ne_zero_of_avoids hb
  let G : Set E[X] := {C (b : E)⁻¹, C r⁻¹ * X}
  let A := Algebra.adjoin K G
  let B := T.map (CAlgHom : E →ₐ[K] E[X]) ⊔ A
  have hf : A.FG := Subalgebra.fg_def.mpr
    ⟨G, (Set.finite_singleton _).insert _, rfl⟩
  have hT := (Subalgebra.fg_iff_finiteType T).mpr inferInstance
  have inc : A ≤ B := le_sup_right
  have hB : C (b : E)⁻¹ ∈ B := inc (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hX : C r⁻¹ * X ∈ B :=
    inc (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine ⟨B, (Subalgebra.fg_iff_finiteType _).mp ((hT.map _).sup hf), ?_⟩
  intro p hp
  rw [p.as_sum_support]
  apply B.sum_mem
  intro n _
  let z := p.coeff n
  have hs : z ∈ M.piece n := hp n
  have hreg (q : PrimeSpectrum T) (hq : b ∉ q.asIdeal) :
      LocalIdeal q.asIdeal ⊤ (r ^ n * z) := by
    rw [localIdeal_top, ← c.localRing]
    exact (hr.iff_mem ⟨_,hu' (c.mem_basic.mpr hq)⟩ _).mp (hs _)
  obtain ⟨d,u,_,he⟩ := clear_on_basic hreg
  have hc : C (u : E) ∈ B :=
    (le_sup_left : T.map (CAlgHom : E →ₐ[K] E[X]) ≤ B) ⟨u,u.property,rfl⟩
  have hcz : C (r ^ n * z) ∈ B := by
    have h := B.mul_mem hc (B.pow_mem hB d)
    rwa [← he, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ hn,
      one_pow, mul_one] at h
  have h := B.mul_mem hcz (B.pow_mem hX n)
  rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, mul_right_comm,
    ← mul_pow, mul_inv_cancel₀ hr.nz, one_pow, one_mul, C_mul_X_pow_eq_monomial] at h
  exact h

end ProjBridge
end
