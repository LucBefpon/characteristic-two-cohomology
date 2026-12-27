import PhaseTwo.ManuscriptLateSpComponents

/-! # Theorem 12.6, reducedness

Use the two original equation ideals before taking any radicals. The
right side is the existence of an affine group scheme isomorphism
with a finite product of the standard symplectic matrix groups, with
the empty product allowed.
-/
namespace PhaseTwo.ManuscriptLate
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Either of the original schemes is reduced precisely for products
of symplectic groups. -/
theorem theorem_reduced (red : G.Reductive) :
    (IsReduced (G.Q ⧸ G.polyD.equations) ↔ Sp.IsProduct G) ∧
    (IsReduced (A ⧸ Inversion.equations G.σ) ↔ Sp.IsProduct G) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  have h := Sp.collect _ d le_rfl red
  exact ⟨⟨fun hl => h (.inl hl),fun hp => (hp.sufficient red).1⟩,
    ⟨fun hg => h (.inr hg),fun hp => (hp.sufficient red).2⟩⟩

end PhaseTwo.ManuscriptLate
