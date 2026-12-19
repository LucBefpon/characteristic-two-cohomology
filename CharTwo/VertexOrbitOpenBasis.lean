import CharTwo.VertexOrbitOpenLeading

/-!
# Generic freeness before localization

A family independent over B and spanning up to powers of a single
denominator yields a free basis after localization. No finite rank is
assumed. We first construct the family in the original algebra.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {I A B : Type} [Fintype I] [LinearOrder I] [CommRing A] [CommRing B] [Algebra B A]

def saturation (s : B) (M : Submodule B A) : Submodule B A where
  carrier := {x | ∃ n : ℕ, s^n • x ∈ M}
  zero_mem' := ⟨0,by rw [smul_zero]; exact M.zero_mem⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨m+n,?_⟩
    rw [smul_add,pow_add,mul_smul,mul_smul,smul_comm (s^m) (s^n) x]
    exact M.add_mem (M.smul_mem _ hx) (M.smul_mem _ hy)
  smul_mem' := by
    rintro b x ⟨n,hx⟩
    exact ⟨n,by rw [smul_comm]; exact M.smul_mem _ hx⟩

theorem saturation_cancel {s : B} {M : Submodule B A} {x : A}
    (h : s • x ∈ saturation s M) : x ∈ saturation s M := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [pow_succ,mul_smul]; exact hn⟩

theorem Reduction.spans {s : B} {v : I → A} (h : Reduction s v)
    (hv : Function.Surjective (MvPolynomial.aeval (R := B) v)) :
    ∀ x : A, ∃ n : ℕ, s^n • x ∈ Submodule.span B (Set.range (standard B v)) := by
  let M := Submodule.span B (Set.range (standard B v))
  suffices hh : Submodule.span B (Set.range (monomial v)) ≤ saturation s M by
    rw [monomial_span v hv] at hh
    exact fun _ => hh trivial
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  change monomial v e ∈ saturation s M
  induction e using (exponent_wf (I := I)).induction with
  | h e ih =>
    by_cases he : leading B v e
    · apply saturation_cancel
      have hl : lower B v e ≤ saturation s M := by
        apply Submodule.span_le.mpr
        rintro _ ⟨f,hf,rfl⟩
        exact ih f (show toLex f < toLex e from hf)
      exact hl (h e he)
    exact ⟨0,by rw [pow_zero,one_smul]; exact Submodule.subset_span ⟨⟨e,he⟩,rfl⟩⟩

/-- A basis with one common denominator, allowing arbitrary indexing sets. -/
def BasisOn (B : Type) [CommRing B] (A : Type) [CommRing A] [Algebra B A] (s : B) : Prop :=
  ∃ (J : Type) (u : J → A), LinearIndependent B u ∧
    ∀ x : A, ∃ n : ℕ, s^n • x ∈ Submodule.span B (Set.range u)

theorem exists_basisOn (B A : Type) [CommRing B] [IsDomain B] [CommRing A]
    [Algebra B A] [h : Algebra.FiniteType B A] : ∃ s : B, s ≠ 0 ∧ BasisOn B A s := by
  classical
  obtain ⟨S,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  let e := Fintype.equivFin S
  let := LinearOrder.lift' e e.injective
  rw [MvPolynomial.aeval_unique q] at hq
  let v := q ∘ MvPolynomial.X
  obtain ⟨s,hs,hv⟩ := reduction (B := B) v
  exact ⟨s,hs,Standard B v,standard B v,standard_independent B v,hv.spans hq⟩

end
end CharTwo.OrbitOpen
