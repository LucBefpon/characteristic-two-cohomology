import PhaseTwo.DLeviOrder
import CharTwo.VertexClosedFunctor

/-! # Uniqueness of a reductive subgroup with the specified torus and roots -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}


theorem scheme_eq_iff (red : G.Reductive) (d : F.Data) (redL : L.Reductive)
    (redM : M.Reductive) (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (hi : Matches ι e) (hj : Matches μ f) (a : J.Data) (b : P.Data) :
    roots a e = roots b f ↔ ∀ (R : Type) [CommRing R] [Algebra K R],
      (ι.point (R := R)).range = (μ.point (R := R)).range := by
  have h := scheme_iff red d redL redM hι hμ hi hj a b
  have k := scheme_iff red d redM redL hμ hι hj hi b a
  exact ⟨fun he R _ _ => le_antisymm (h.mp he.le R) (k.mp he.ge R),
    fun he => Set.Subset.antisymm (h.mpr fun R _ _ => (he R).le) (k.mpr fun R _ _ => (he R).ge)⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem unique_of_images (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R],
      (ι.point (R := R)).range = (μ.point (R := R)).range) :
    ∃! u : L.Isomorphism M, μ.comp u.hom = ι ∧ ι.comp u.inv = μ := by
  obtain ⟨u,v,hu,hv,hl,hr⟩ := hι.unique_of_range hμ h
  refine ⟨⟨u,v,hl,hr⟩,⟨hu,hv⟩,?_⟩
  rintro ⟨p,q,hp,hq⟩ ⟨he,hf⟩
  have h₁ : p = u := hμ.cancel (he.trans hu.symm)
  have h₂ : q = v := hι.cancel (hf.trans hv.symm)
  subst p q
  rfl

theorem unique_of_roots (red : G.Reductive) (d : F.Data) (redL : L.Reductive)
    (redM : M.Reductive) (hι : ι.ClosedImmersion) (hμ : μ.ClosedImmersion)
    (hi : Matches ι e) (hj : Matches μ f) (h : roots a e = roots b f) :
    ∃! u : L.Isomorphism M, μ.comp u.hom = ι ∧ ι.comp u.inv = μ :=
  unique_of_images hι hμ ((scheme_eq_iff red d redL redM hι hμ hi hj a b).mp h)


end
end PhaseTwo.DLevi
