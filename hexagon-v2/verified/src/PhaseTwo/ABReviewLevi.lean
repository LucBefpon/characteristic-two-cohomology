import PhaseTwo.ABReviewScalar
import CharTwo.TorusFlags

/-! # Levi restriction from ground-field torus centralizers -/

namespace PhaseTwo.ABReview
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K A} {G : AffineGroup K B} {T : AffineGroup K C}
    {ι : L.Hom G} {τ : T.Hom G}


/-- A torus subgroup may be anisotropic over K. Its geometric fiber is
a smooth torus with its full integral coordinate lattice. -/
structure TorusSubgroup (τ : T.Hom G) : Prop where
  closed : τ.ClosedImmersion
  smooth : T.Smooth
  split : (T.extendField (AlgebraicClosure K)).IsSplitTorus

theorem torus_in_group (h : τ.ClosedImmersion) (s : T.IsSplitTorus) :
    ∃ r : ℕ, ∃ D : G.Torus r, D.τ.range = (τ.point (R := K)).range := by
  obtain ⟨r,D,hd⟩ := s
  let E : G.Torus r := Torus.ofCoordinates (τ.point.comp D.τ)
    (fun a => D.regular (τ.pull a)) (by
      intro i
      obtain ⟨c,hc⟩ := D.coordinates i
      obtain ⟨b,rfl⟩ := h c
      exact ⟨b,hc⟩)
  refine ⟨r,E,le_antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨D.τ t,rfl⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨y,rfl⟩ := hd t
  exact ⟨y,rfl⟩

variable [CharP K 2]

theorem IsCentralizer.levi [IsAlgClosed K] [Algebra.FiniteType K C]
    (h : IsCentralizer ι τ) (redL : L.Reductive)
    (hτ : τ.ClosedImmersion) (hs : T.Smooth) (ht : T.IsSplitTorus) : IsLevi ι := by
  obtain ⟨r,D,hd⟩ := torus_in_group hτ ht
  apply isLevi_of_centralizer redL h.closed D
  rw [hd]
  apply Subgroup.ext
  intro x
  rw [h.image,centralizes_at_points (T.separating_of_smooth hs),Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨t,rfl⟩
    exact h t
  exact fun h t => h _ ⟨t,rfl⟩

variable [Algebra.FiniteType K B]

theorem IsCentralizer.geometric (h : IsCentralizer ι τ) (redL : L.Reductive)
    (hτ : TorusSubgroup τ) : IsLevi (ι.scalarExtension (AlgebraicClosure K)) := by
  let := hτ.closed.finite_type
  exact (h.scalar (AlgebraicClosure K)).levi (redL.extendField _)
    (closed_scalar _ hτ.closed) (Smooth.extendField (G := T) _ hτ.smooth) hτ.split

/-- Theorem A and the factorization of Corollary 7.5 for a centralizer
presented directly over K. Derived closedness supplies finite type for L. -/
theorem restriction (redL : L.Reductive) (redG : G.Reductive)
    (ht : TorusSubgroup τ) (h : IsCentralizer ι τ) :
    letI := h.closed.finite_type
    (∀ x, ι.pullT (splitting redG x) = splitting redL (ι.pullExt x)) ∧
    Function.Surjective ι.pullExt ∧ Function.Surjective ι.pullT ∧
    (∀ q, ∀ y ∈ L.F q, ∃ x ∈ G.F q, ι.pullT x = y) ∧
    (∀ q, (G.FirstExtq q).map ι.pullExt.toLinearMap = L.FirstExtq q ∧
      Ideal.map ι.pullT (G.F q) = L.F q) ∧
    ∀ f : G.FirstExt →ₐ[K] L.FirstExt, L.extAction.Over G.extAction ι f →
      (∀ q, ∀ a ∈ G.FirstExtq q, f a ∈ L.FirstExtq q) ∧
      (∀ a, ι.pullExt a = 0 → f a = 0) ∧
      ∃! ψ : L.FirstExt →ₐ[K] L.FirstExt, L.extAction.Equivariant L.extAction ψ ∧
        (∀ q, ∀ b ∈ L.FirstExtq q, ψ b ∈ L.FirstExtq q) ∧ f = ψ.comp ι.pullExt := by
  let := h.closed.finite_type
  exact theoremA_levi redL redG ι (h.geometric redL ht)


end
end PhaseTwo.ABReview
