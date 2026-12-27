import PhaseTwo.UpperFieldMaximal

/-! # Matched geometric flags for split maximal tori of either group -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] {σ : (splitTorus K r).Hom G}
variable [IsAlgClosed L] [CharP L 2] [CharP K 2] [Algebra.FiniteType K A]
    (h : SplitMaximal L σ) (red : G.Reductive)

/-- Choose positive roots after fixing the torus chart, preserving the
given order of its split coordinates. -/
abbrev SplitMaximal.flag : (G.extendField L).Flag :=
  let T := (HeightConjugate.scalar_closed L (asSplit_closed h.1)).torus
  let ex := T.opposite_pair (T.structureCriteria (red.extendField L) h.maximal) (red.extendField L)
  ⟨r,T,h.maximal,ex.choose,ex.choose_spec.choose,ex.choose_spec.choose_spec.1,
    ex.choose_spec.choose_spec.2.1,ex.choose_spec.choose_spec.2.2⟩

omit [CharP K 2] in
theorem SplitMaximal.chart (t : TorusPoints L r) :
    (σ.scalarExtension L).point (parameter K t) = (h.flag red).T.τ t :=
  (geometric_torus h.1 t).symm

theorem SplitMaximal.matches : Matches (h.flag red) (twistChart σ) :=
  matches_twist (h.chart red)

open HeightField
variable {τ : (splitTorus K r).Hom G.frobeniusTwist}

theorem SplitMaximal.twisted (ht : SplitMaximal L τ) :
    Matches (ordinaryFlag red (ht.flag (twist_red red))) τ :=
  (matches_iff red _).mpr (ht.chart (twist_red red))

end PhaseTwo.UpperField
