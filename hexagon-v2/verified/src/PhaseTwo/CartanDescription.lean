import PhaseTwo.CartanProduct
import PhaseTwo.CartanRelative

/-! # The original-field decomposition with rational and split descriptions -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
variable [CharP K 2] [Algebra.FiniteType K A] {U : G.frobeniusTwist.AlgebraAction R}
    (u : Chart X J P d) (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) [FiniteDimensional K E] [IsGalois K E]

structure Description (u : Chart X J P d) (red : G.Reductive) (hs : UpperField.Matches F σ)
    (U : G.frobeniusTwist.AlgebraAction R) : Prop where
  canonical : Canonical X J P
  direct : ∀ [DecidableEq (Label X J)], DirectSum.IsInternal (part (X := X) (J := J))
  factor : X.Over U G.relativeFrobenius (AlgHom.id K R)
  relative : endomorphisms U J = endomorphisms X J
  rational : ∀ a, U.rep.Intertwines U.rep ((u.system red hs).projection a)
  height : (u.system red hs).Grade J (fun i => d.height i.val)
  degree : (u.system red hs).Grade P d.charDegree
  multiplicative : (u.system red hs).Multiplicative
  commutant : (u.system red hs).Commutant (endomorphisms U J)
  fields : Nonempty ((endomorphisms U J) ≃ₐ[K]
    (∀ a : (u.system red hs).Index, (u.system red hs).field ((u.system red hs).choose a)))
  minimal : ∀ T, GaloisBlock.System.Minimal (endomorphisms U J) T ↔
      ∃! a, T = (u.system red hs).projection a
  placement : ∀ (a : (u.system red hs).Index) (i : d.Λ), i ∈ a.val →
    canonical.bidegree (u.labels red hs a) = (d.height i.val,d.charDegree i)
  dimension : ∀ a : (u.system red hs).Index,
    Module.finrank K (part (u.labels red hs a)) =
      ∑ i ∈ a.val, Module.finrank L (d.nabla i.val)
  sections : ∀ a : (u.system red hs).Index,
    Nonempty (E ⊗[K] part (u.labels red hs a) ≃ₗ[E] ((j : a.val) → induced d j.val.val))
  product : ∀ a b c : (u.system red hs).Index,
    occurs (u.labels red hs a) (u.labels red hs b) (u.labels red hs c) ↔
      ∃ i ∈ a.val, ∃ j ∈ b.val, i+j ∈ c.val
  bidegree : ∀ a b c, occurs a b c →
    canonical.bidegree c = canonical.bidegree a + canonical.bidegree b

theorem description (hf : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    Description u red hs U where
  canonical := u.canonical red hs
  direct := (u.canonical red hs).direct
  factor := hf
  relative := endomorphisms_eq red hf J
  rational := u.relative_projection red hf hs
  height := u.gradeHeight red hs
  degree := u.gradeDegree red hs
  multiplicative := u.multiplicative red hs
  commutant := u.relative_commutant red hf hs
  fields := ⟨u.relativeEquiv red hs hf⟩
  minimal := u.relative_minimal red hf hs
  placement a _ hi := u.label_degree red hs a hi
  dimension := u.piece_dimension red hs
  sections a := ⟨u.sections red hs a⟩
  product := u.occurs_iff red hs
  bidegree _ _ _ h := u.additive red hs h

end
end PhaseTwo.WeightBlock
