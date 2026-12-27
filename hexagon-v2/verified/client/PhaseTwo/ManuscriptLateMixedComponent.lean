import PhaseTwo.ManuscriptLateMixedBD
import PhaseTwo.ManuscriptLateMixedG2
import PhaseTwo.ManuscriptLateDiagramDescent

/-! # Corollary 12.5, transport of the component condition -/
namespace PhaseTwo.ManuscriptLate.Mixed
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.AstraSprint.Lines
open PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {K A B R S C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {L : AffineGroup K C}
    {f : R →ₐ[K] A} {g : S →ₐ[K] B}

open CharTwo.DegreeTable CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open Diagram
variable {F : G.Flag} {d : F.Data} {J : H.Flag} {e : J.Data}
    {n : ℕ} {T : CartanSystem n} {ι : H.Hom G} {P : Finset (Node d)}

/-- The Cartan diagram has no connected component E₆, E₇, E₈ or F₄. -/
structure NoEF (d : F.Data) : Prop where
  E6 : IsEmpty (Component d typeE6)
  E7 : IsEmpty (Component d typeE7)
  E8 : IsEmpty (Component d typeE8)
  F4 : IsEmpty (Component d typeF4)

/-- A union of connected components with all Cartan entries preserved. -/
structure Part (e : J.Data) (d : F.Data) where
  f : Node e → Node d
  inj : Function.Injective f
  entry : ∀ i j, cartan e i j = cartan d (f i) (f j)
  closed : ∀ i j, 0 < off d (f i) j → ∃ k, f k = j

def Part.of_equiv (u : Node e ≃ Node d) (h : ∀ i j, cartan e i j = cartan d (u i) (u j)) :
    Part e d := ⟨u,u.injective,h,fun _ j _ => u.surjective j⟩

def Part.component (u : Part e d) (c : Component e T) : Component d T where
  node := u.f ∘ c.node
  injective := u.inj.comp c.injective
  entries i j := (u.entry _ _).symm.trans (c.entries _ _)
  closed i y hy := by
    obtain ⟨j,rfl⟩ := u.closed _ _ hy
    have hp : 0 < off e (c.node i) j := by
      change 0 < off d (u.f (c.node i)) (u.f j) at hy
      simpa only [off,u.inj.eq_iff,← u.entry] using hy
    obtain ⟨k,rfl⟩ := c.closed _ _ hp
    exact ⟨k,rfl⟩

theorem Part.noEF (u : Part e d) (h : NoEF d) : NoEF e :=
  ⟨⟨fun c => h.E6.false (u.component c)⟩,⟨fun c => h.E7.false (u.component c)⟩,
    ⟨fun c => h.E8.false (u.component c)⟩,⟨fun c => h.F4.false (u.component c)⟩⟩

def complement (h : Blocks.Factor d Pᶜ ι e)
    (ho : ∀ i ∈ P, ∀ j ∈ Pᶜ, cartan d j i = 0) : Part e d where
  f := h.node
  inj := h.injective
  entry := h.entry
  closed i j hj := by
    apply (h.region _).mp
    rw [Finset.mem_compl]
    intro hj'
    have hi := (h.region _).mpr ⟨i,rfl⟩
    have hn : h.node i ≠ j := fun he => Finset.mem_compl.mp hi (he.symm ▸ hj')
    rw [off,ite_eq_right hn,ho _ hj' _ hi,neg_zero] at hj
    exact (lt_irrefl _ hj)

theorem smaller (h : Blocks.Factor d Pᶜ ι e) (hn : P.Nonempty) :
    Fintype.card (Node e) < Fintype.card (Node d) := by
  apply Fintype.card_lt_of_injective_not_surjective h.node h.injective
  intro he
  obtain ⟨i,hi⟩ := hn
  exact Finset.mem_compl.mp ((h.region i).mpr (he i)) hi

end
end PhaseTwo.ManuscriptLate.Mixed
