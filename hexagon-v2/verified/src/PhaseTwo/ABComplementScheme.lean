import PhaseTwo.ABComplementCommon

/-! # Levis are exactly the scheme centralizers of tori -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w : G.Point R}
open PhaseTwo.Rep


omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_split (T : G.Torus r) : (Hull.scheme T.τ.range).IsSplitTorus := by
  let j := Hull.incl T.τ.range
  let q := (T.chartEquiv K).symm.toMonoidHom
  have he (t) : j.point (q t) = T.τ t := T.chartEquiv_ground t
  refine ⟨r,Torus.ofCoordinates q ?_ ?_,(T.chartEquiv K).symm.surjective⟩
  · intro b
    have hj : j.ClosedImmersion := Hull.onto _
    obtain ⟨a,rfl⟩ := hj b
    obtain ⟨S,c,h⟩ := T.regular a
    exact ⟨S,c,fun t => by rw [← Hom.point_eval,he,h]⟩
  · intro i
    obtain ⟨a,h⟩ := T.coordinates i
    exact ⟨j.pull a,fun t => by rw [← Hom.point_eval,he,h]⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_scheme_test :
    ABReview.Centralizes (Hull.incl T.τ.range) w ↔ TorusCommutes T w := by
  rw [scheme_test (Hull.separating _)]
  constructor
  · intro h t
    rw [← T.chartEquiv_ground t]
    exact (h _).symm
  intro h g
  obtain ⟨t,rfl⟩ := (T.chartEquiv K).symm.surjective g
  rw [T.chartEquiv_ground]
  exact (h t).symm

theorem scheme_centralizer (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion)
    (he : (ι.point (R := K)).range = T.central ⊤) :
    ABReview.IsCentralizer ι (Hull.incl T.τ.range) := by
  constructor
  · intro R _ _
    exact hc.injective
  intro R _ _ x
  rw [centralizer_iff redL red hc he,torus_scheme_test]

theorem levi_iff_scheme_centralizer (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ∃ (s : ℕ) (T : G.Torus s),
      ABReview.IsCentralizer ι (Hull.incl T.τ.range) := by
  constructor
  · rintro ⟨hc,s,D,he⟩
    exact ⟨s,D,scheme_centralizer redL red hc he⟩
  rintro ⟨s,D,h⟩
  exact h.levi redL (Hull.onto _) (Hull.smooth _ D.connected_points) (torus_split D)

/-- An equivalent statement quantifying directly over algebraic tori.
Closedness of the alleged Levi is a consequence of the functorial condition. -/
theorem levi_iff_torus (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C)
      (D : AffineGroup K C) (τ : D.Hom G),
      D.Smooth ∧ D.IsSplitTorus ∧ τ.ClosedImmersion ∧ ABReview.IsCentralizer ι τ := by
  constructor
  · intro h
    obtain ⟨_,T,ht⟩ := (levi_iff_scheme_centralizer redL red).mp h
    refine ⟨_,_,_,_,Hull.incl T.τ.range,Hull.smooth _ T.connected_points,torus_split T,?_,ht⟩
    exact Hull.onto _
  rintro ⟨C,_,_,D,τ,hs,ht,hc,h⟩
  let := hc.finite_type
  exact h.levi redL hc hs ht

end
end PhaseTwo.ABComplement
