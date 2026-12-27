import PhaseTwo.SplitOpenRegular
import CharTwo.SymbolPairData

/-! # Regular semisimple elements separating a prescribed finite set of weights -/

namespace PhaseTwo.SplitOpen
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {L A : Type} [Field L] [CommRing A] [Algebra L A] [IsAlgClosed L] [CharP L 2]
    [Algebra.FiniteType L A] {G : AffineGroup L A} {r : ℕ}

theorem exists_regular_open (red : G.Reductive) (F : G.Flag) (S : Finset F.P) :
    ∃ a : A, a ≠ 0 ∧ ∀ y : G.Point L, y.eval a ≠ 0 →
      ∃ (h : G.Point L) (t : TorusPoints L F.rank), y = h * F.T.τ t * h⁻¹ ∧
        F.T.RegularAd t ∧ Set.InjOn (fun i => (character i t : L)) (↑S : Set F.P) := by
  obtain ⟨b,⟨t,ht⟩,hp⟩ := regular_test F.T S
  obtain ⟨a,ha,h⟩ := conjugate_open red F.T ht (hp t ht).1
  refine ⟨a,ha,fun y hy => ?_⟩
  obtain ⟨g,_,x,⟨hx,hb⟩,he⟩ := h y hy
  rw [F.T.maximal_central_eq red F.maximal] at hx
  obtain ⟨v,rfl⟩ := hx
  exact ⟨g⁻¹,v,by rw [inv_inv]; exact he.symm,hp v hb⟩

theorem exists_open (red : G.Reductive) (F : G.Flag) (S : Finset F.P) :
    ∃ a : A, a ≠ 0 ∧ ∀ y : G.Point L, y.eval a ≠ 0 →
      ∃ (h : G.Point L) (t : TorusPoints L F.rank), y = h * F.T.τ t * h⁻¹ ∧
        Set.InjOn (fun i => (character i t : L)) (↑S : Set F.P) := by
  obtain ⟨a,ha,h⟩ := exists_regular_open red F S
  refine ⟨a,ha,fun y hy => ?_⟩
  obtain ⟨g,t,he,_,ht⟩ := h y hy
  exact ⟨g,t,he,ht⟩

theorem exists_moved (red : G.Reductive) (F : G.Flag) (S : Finset F.P) :
    ∃ a : A, a ≠ 0 ∧ ∀ y : G.Point L, y.eval a ≠ 0 →
      ∃ (g : G.Point L) (t : TorusPoints L F.rank),
        y = ((Isomorphism.inner g).moveFlag F).T.τ t ∧
        F.T.RegularAd t ∧ Set.InjOn (fun i => (character i t : L)) (↑S : Set F.P) := by
  obtain ⟨a,ha,h⟩ := exists_regular_open red F S
  refine ⟨a,ha,fun y hy => ?_⟩
  obtain ⟨g,t,he,ht⟩ := h y hy
  refine ⟨g⁻¹,t,?_,ht⟩
  change y = (conjugate g⁻¹).point (F.T.τ t)
  rw [conjugate_at,inv_inv,he]

end
end PhaseTwo.SplitOpen
