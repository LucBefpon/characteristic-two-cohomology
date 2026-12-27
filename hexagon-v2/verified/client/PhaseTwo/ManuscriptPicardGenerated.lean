import PhaseTwo.ManuscriptPicardLineGenerate
import PhaseTwo.ManuscriptPicardJacobianFormula
import PhaseTwo.DerivedCoverPerfect

/-!
# Generation by geometric p-elements

A smooth connected group with perfect geometric point group is generated
by p-elements. Only the positive-characteristic argument is needed here.
This supplies the generation input to equivariant Picard descent.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [IsAlgClosed L]

omit [IsAlgClosed L] in
theorem generated_closed [IsAlgClosed K] (hs : SmoothConnected G)
    (hp : _root_.commutator (G.Point K) = ⊤) : Generated p G K := by
  let := hs.domain p
  let S := Subgroup.closure {x : G.Point K | Power p x}
  have hS (x) (hx : Power p x) : x ∈ S := Subgroup.subset_closure hx
  let : S.Normal := by
    constructor
    intro x hx g
    change x ∈ S.comap (MulAut.conj g).toMonoidHom
    apply (Subgroup.closure_le _).mpr _ hx
    exact fun y hy => hS _ ((show Power p y from hy).conjugate g)
  exact FlagImage.generate (S := S) hp (hs.connected K)
    (fun _ => FlagImage.dense p hp hS)

theorem generated (hs : SmoothConnected G) (hp : _root_.commutator (G.Point L) = ⊤) :
    Generated p G L := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let e := G.restrictPoint L L
  have hp' := DerivedCover.perfect_quotient e.symm.toMonoidHom e.symm.surjective hp
  have h := generated_closed (p := p) (hs.extend L) hp'
  unfold Generated at *
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := e.surjective x
  change y ∈ (Subgroup.closure {x : G.Point L | Power p x}).comap e.toMonoidHom
  apply (Subgroup.closure_le _).mpr _ (show y ∈ Subgroup.closure
    {z : (G.extendField L).Point L | Power p z} by rw [h];trivial)
  rintro z ⟨n,hn⟩
  change e z ∈ Subgroup.closure {x : G.Point L | Power p x}
  exact Subgroup.subset_closure (show Power p (e z) from ⟨n,by rw [← map_pow,hn,map_one]⟩)

variable [Algebra.FiniteType K B] [FiniteDimensional K E] [IsGalois K E]

theorem Cover.formula_perfect (h : Cover π) (hs : SmoothConnected H) (d : SplitRegular p H E L)
    (hp : _root_.commutator (H.Point L) = ⊤) (hf : CharacterRank (H.extendField L)) :
    h.Formula p :=
  h.formula_characters hs d (generated hs hp) hf

end PhaseTwo.ManuscriptPicard.Unipotent
