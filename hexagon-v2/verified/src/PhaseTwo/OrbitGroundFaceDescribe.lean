import PhaseTwo.OrbitGroundFaceDescription

/-! # Proof of the intrinsic orbit description and multiplicative support -/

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


def faceSections (a : active (u.system red hs) Z) :
    E ⊗[K] part (faceLabels b u red hs h a) ≃ₗ[E]
      ((j : a.val.val) → induced d j.val.val) := by
  have e : part (b.ambient (u.canonical red hs) (faceLabels b u red hs h a)) =
      (u.system red hs).piece a.val := by rw [faceLabels_ambient,u.part_labels]
  let w := (b.partEquiv (u.canonical red hs) (faceLabels b u red hs h a)).trans
    (LinearEquiv.ofEq _ _ e)
  exact (LinearEquiv.baseChange K E _ _ w).trans (u.sections red hs a.val)

include hy in
theorem describe : Description b u red hs h Y' where
  canonical := b.canonical (u.canonical red hs)
  direct := (b.canonical (u.canonical red hs)).direct
  relative := endomorphisms_eq red hy V
  rational a := (WeightBlock.twist_iff red.smooth hy _).mpr (WeightBlock.equivariant a)
  fields := by
    rw [endomorphisms_eq red hy V]
    exact ⟨b.fieldEquiv (u.canonical red hs) (u.commutant red hs)
      (b.select h (u.commutant red hs) (u.multiplicative red hs))⟩
  projection := b.labels_map (u.canonical red hs) h.cut (u.labels red hs) (u.labels_val red hs)
  image := b.labels_part (u.canonical red hs) h.cut (u.labels red hs) (u.labels_val red hs)
  active := h.cut.alive_iff
  placement a i hi := by
    rw [b.bidegree,faceLabels_ambient]
    exact u.label_degree red hs a.val hi
  dimension a := by
    rw [(b.partEquiv (u.canonical red hs) _).finrank_eq,faceLabels_ambient]
    exact u.piece_dimension red hs a.val
  size a i hi := by
    rw [(b.partEquiv (u.canonical red hs) _).finrank_eq,faceLabels_ambient]
    exact u.piece_size red hs a.val i hi
  sections a := ⟨faceSections b u red hs h a⟩
  product a z w := by
    rw [b.part_occurs (u.canonical red hs),faceLabels_ambient,faceLabels_ambient,faceLabels_ambient]
    exact u.occurs_iff red hs a.val z.val w.val
  bidegree a z w hw := by
    rw [b.bidegree,b.bidegree,b.bidegree]
    exact u.additive red hs ((b.part_occurs (u.canonical red hs) a z w).mp hw)

end
end PhaseTwo.OrbitGroundFace
