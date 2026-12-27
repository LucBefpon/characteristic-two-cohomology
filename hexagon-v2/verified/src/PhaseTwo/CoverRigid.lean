import PhaseTwo.Etale

/-!
# Uniqueness of lifts modulo a nil ideal

The nil ideal need not have a common nilpotence exponent. Use a finite
set of algebra generators to isolate the nilpotent differences.
-/
namespace PhaseTwo.CoverField
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {L R B D : Type} [Field L] [CommRing R] [Algebra L R]
    [CommRing B] [Algebra L B] [CommRing D] [Algebra L D] {f : R →ₐ[L] B}

theorem nil_ideal {S : Type} [CommRing S] {I : Ideal S} (hg : I.FG)
    (hn : I ≤ nilradical S) : IsNilpotent I := by
  obtain ⟨n,h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) hn hg
  exact ⟨n,le_bot_iff.mp h⟩

theorem unique_nil (hp : Etale.Certificate f) {u v : B →ₐ[L] D} (he : u.comp f = v.comp f)
    (hn : ∀ b, IsNilpotent (u b - v b)) : u = v := by
  let := f.toRingHom.toAlgebra
  let : Algebra.FinitePresentation R B := hp.presentation
  obtain ⟨n,p,hs,_⟩ := Algebra.FinitePresentation.out (R := R) (A := B)
  let F := fun i : Fin n => u (p (X i)) - v (p (X i))
  let I := Ideal.span (Set.range F)
  have hg : I.FG := Submodule.fg_def.mpr ⟨_,Set.finite_range F,rfl⟩
  have hnil : IsNilpotent I := nil_ideal hg (Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact mem_nilradical.mpr (hn _)))
  let q := Ideal.Quotient.mkₐ L I
  have hker : RingHom.ker q = I := Ideal.Quotient.mkₐ_ker L I
  have h : q.comp u = q.comp v := by
    have ha : (q.comp u).toRingHom.comp p.toRingHom =
        (q.comp v).toRingHom.comp p.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e : p (C r) = f r := p.commutes r
        change q (u (p (C r))) = q (v (p (C r)))
        rw [e]
        exact congrArg q (DFunLike.congr_fun he r)
      intro i
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (show F i ∈ Set.range F from ⟨i,rfl⟩))
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := hs b
    exact DFunLike.congr_fun ha a
  obtain ⟨w,_,hw⟩ := hp.lifts (z := q) (Ideal.Quotient.mkₐ_surjective L I)
    (hker.symm ▸ hnil) (u.comp f) (q.comp u) rfl
  exact (hw u ⟨rfl,rfl⟩).trans (hw v ⟨h.symm,he.symm⟩).symm

end
end PhaseTwo.CoverField
