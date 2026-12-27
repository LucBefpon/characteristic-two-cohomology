import PhaseTwo.OrbitGroundFaceFields
import PhaseTwo.CartanDescription

/-! # Description by the surviving orbit blocks in any splitting chart -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction WeightBlock
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K R} {V : ℤ → Submodule K S}
variable {D : ℕ → Submodule K R} {Q : ℕ → Submodule K S}
    (b : Retraction X Y U V D Q f)
open GroundSection
variable [CharP K 2] [CharP E 2] [Algebra.FiniteType K A]
    {L : Type} [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    (u : Chart X U D d) (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F σ) [FiniteDimensional K E] [IsGalois K E]
    {Z : Set d.Λ} (h : Supports (u.system red hs) f Z Q d.charDegree)
    {Y' : G.frobeniusTwist.AlgebraAction S}
    (hy : Y.Over Y' G.relativeFrobenius (AlgHom.id K S))


def faceLabels : active (u.system red hs) Z ≃ Label Y V :=
  b.labels (u.canonical red hs) h.cut (u.labels red hs) (u.labels_val red hs)

omit [CharP K 2] in
theorem faceLabels_ambient (a : active (u.system red hs) Z) :
    b.ambient (u.canonical red hs) (faceLabels b u red hs h a) = u.labels red hs a.val :=
  b.labels_ambient (u.canonical red hs) h.cut (u.labels red hs) (u.labels_val red hs) a

/-- Intrinsic decomposition into simultaneous height and polynomial degree pieces,
rational projections, and the exact split and nonsplit dimension formulas. -/
structure Description (b : Retraction X Y U V D Q f) (u : Chart X U D d) (red : G.Reductive)
    (hs : UpperField.Matches F σ) (h : Supports (u.system red hs) f Z Q d.charDegree)
    (Y' : G.frobeniusTwist.AlgebraAction S) : Prop where
  canonical : Canonical Y V Q
  direct : ∀ [DecidableEq (Label Y V)], DirectSum.IsInternal (part (X := Y) (J := V))
  relative : endomorphisms Y' V = endomorphisms Y V
  rational : ∀ a : Label Y V, Y'.rep.Intertwines Y'.rep a.val
  fields : Nonempty ((endomorphisms Y' V) ≃ₐ[K]
    (∀ a : active (u.system red hs) Z, (u.system red hs).field ((u.system red hs).choose a.val)))
  projection : ∀ a x, (faceLabels b u red hs h a).val (f x) =
    f ((u.system red hs).projection a.val x)
  image : ∀ a, part (faceLabels b u red hs h a) = imageRow (u.system red hs) f a.val
  active : ∀ a : (u.system red hs).Index, imageRow (u.system red hs) f a ≠ ⊥ ↔
    a ∈ OrbitGroundFace.active (u.system red hs) Z
  placement : ∀ a i, i ∈ a.val.val →
    canonical.bidegree (faceLabels b u red hs h a) = (d.height i.val,d.charDegree i)
  dimension : ∀ a, Module.finrank K (part (faceLabels b u red hs h a)) =
    ∑ i ∈ a.val.val, Module.finrank L (d.nabla i.val)
  size : ∀ a i, i ∈ a.val.val → Module.finrank K (part (faceLabels b u red hs h a)) =
    a.val.val.card * Module.finrank L (d.nabla i.val)
  sections : ∀ a, Nonempty (E ⊗[K] part (faceLabels b u red hs h a) ≃ₗ[E]
    ((j : a.val.val) → induced d j.val.val))
  product : ∀ a z w, occurs (faceLabels b u red hs h a) (faceLabels b u red hs h z)
    (faceLabels b u red hs h w) ↔ ∃ i ∈ a.val.val, ∃ j ∈ z.val.val, i+j ∈ w.val.val
  bidegree : ∀ a z w, occurs a z w →
    canonical.bidegree w = canonical.bidegree a + canonical.bidegree z

end
end PhaseTwo.OrbitGroundFace
