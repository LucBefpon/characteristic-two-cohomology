import PhaseTwo.GaloisBlockNatural
import PhaseTwo.CartanIntrinsic

/-! # Common coordinates yield simultaneous orbit decompositions -/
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
variable {S : Type} [CommRing S] [Algebra K S] {Y : G.AlgebraAction S}
    {U : ℤ → Submodule K S} {Q : ℕ → Submodule K S}
    (u : Chart X J P d) (v : Chart Y U Q d) (f : R ≃ₐ[K] S)
    (he : ∀ z, v.iso.equiv (Algebra.TensorProduct.map (AlgHom.id E E) f.toAlgHom z) =
      u.iso.equiv z)
open GaloisBlock
include he

theorem coordinate (z : E ⊗[K] R) :
    v.iso.equiv (GaloisBlock.extend E f z) = u.iso.equiv z := he z

theorem project_coordinate (i : d.Λ) (z : E ⊗[K] R) :
    GaloisBlock.extend E f (project u.iso i z) =
      project v.iso i (GaloisBlock.extend E f z) := by
  apply v.iso.equiv.injective
  rw [coordinate u v f he,equiv_project,equiv_project,coordinate u v f he]

variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)
include red hs

theorem compatible :
    Preserves (u.system red hs) (v.system red hs) f :=
  project_coordinate u v f he

variable [FiniteDimensional K E] [IsGalois K E]

theorem carries_label (i : d.Λ) (x : R) :
    f ((u.labels red hs ((u.system red hs).index i)).val x) =
      (v.labels red hs ((v.system red hs).index i)).val (f x) := by
  rw [Chart.labels_val,Chart.labels_val,System.projection_index,System.projection_index]
  exact (compatible u v f he red hs).ground i x

theorem carries_part (i : d.Λ) (x : R) :
    f x ∈ part (v.labels red hs ((v.system red hs).index i)) ↔
      x ∈ part (u.labels red hs ((u.system red hs).index i)) := by
  rw [fixed,fixed,← carries_label u v f he red hs]
  exact f.injective.eq_iff

end
end PhaseTwo.WeightBlock
