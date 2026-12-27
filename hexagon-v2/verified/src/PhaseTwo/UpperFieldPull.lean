import PhaseTwo.UpperFieldPresentation
import PhaseTwo.UpperFieldEquiv

/-! # Compatible transport of monoid coordinates -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {d : F.Data} {X : G.frobeniusTwist.AlgebraAction R}
    {J : Increasing K R} {D Z : ℕ → Submodule K R}
open HeightField AddMonoidAlgebra
variable {S : Type} [CommRing S] [Algebra K S]
    {Y : G.frobeniusTwist.AlgebraAction S} {I : Increasing K S}
    {D' Z' : ℕ → Submodule K S} {g : R ≃ₐ[K] S}
    (r : Presentation v d Y I D' Z') (hg : RationalIso X Y g)

def via := r.coords.comp (iso v hg).toAlgHom.toRingHom

theorem via_scalar : Scalar.Extends K L (via r hg) :=
  r.scalar.transport (iso v hg).symm AlgEquiv.refl fun y =>
    (congrArg r.coords ((iso v hg).apply_symm_apply y)).symm

theorem via_space {P : Submodule K R} {Q : Submodule K S}
    (h : ∀ x, g x ∈ Q ↔ x ∈ P) (z : AddMonoidAlgebra L d.Λ) :
    z ∈ extendSpace (via_scalar r hg) (P.comap (v.invariants X).val.toLinearMap) ↔
      z ∈ extendSpace r.scalar (Q.comap (v.invariants Y).val.toLinearMap) := by
  rw [mem_extendSpace,mem_extendSpace]
  apply forall_congr'
  intro b
  have he := HeightGraded.part_linear (via_scalar r hg) r.scalar (iso v hg).toLinearMap
    LinearMap.id (fun _ => rfl) b z
  rw [LinearMap.id_apply] at he
  rw [← he]
  exact (h _).symm

variable (hj : ∀ m x, g x ∈ I.space m ↔ x ∈ J.space m)
    (hd : ∀ q x, g x ∈ D' q ↔ x ∈ D q) (hz : ∀ q x, g x ∈ Z' q ↔ x ∈ Z q)

def Presentation.pull : Presentation v d X J D Z where
  coords := via r hg
  scalar := via_scalar r hg
  height m x := (via_space r hg (hj m) x).trans (r.height m x)
  degree q x := (via_space r hg (hd q) x).trans (r.degree q x)
  tail q x := (via_space r hg (hz q) x).trans (r.tail q x)
  weight {σ} hs x b := (iso_weight σ hg b x.val).symm.trans (r.weight hs (iso v hg x) b)
  lines {_} hs i := by
    obtain ⟨y,c,hc,hy⟩ := r.lines hs i
    obtain ⟨x,rfl⟩ := (iso v hg).surjective y
    exact ⟨x,c,hc,hy⟩

def Split.pull (s : Split r) : Split (r.pull hg hj hd hz) where
  equiv := (iso v hg).trans s.equiv
  support x i := s.support (iso v hg x) i

end PhaseTwo.UpperField
