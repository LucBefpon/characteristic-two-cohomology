import PhaseTwo.FrobeniusActionStable
import PhaseTwo.HeightUniversal
import PhaseTwo.HeightGradedInduced

/-! # Relative Frobenius and the intrinsic filtration before and after scalar extension -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded
variable [Algebra.FiniteType K A]

theorem stable_filtration (s : G.Smooth)
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) (J : Increasing K R) :
    Stable J U ↔ Stable J X := by
  exact ⟨fun h m x hy u => (stable_iff s hx _).mp
    (fun v z hz => h m z hz v) u x hy, fun h m x hy u => (stable_iff s hx _).mpr
    (fun v z hz => h m z hz v) u x hy⟩

theorem height_stable (red : G.Reductive)
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    Stable (height red X) U :=
  (stable_filtration red.smooth hx _).mpr (fun m x hy u =>
    HeightField.height_stable red X m u x hy)

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} (d : F.Data)

theorem derived_height_base (red : G.Reductive) (m : ℤ) :
    d.W ((G.extendField L).extUntwist (red.extendField L).smooth).rep m =
      Untwist.sub (extendSpace (G.scalarExt_extends L)
        ((height red G.extAction).space (2*m))) := by
  rw [derived_height, height_space (G.scalarExt_extends L) (G.scalarExt_coaction L) d red]

theorem bar_height_base (red : G.Reductive) (m : ℤ) :
    d.W ((G.extendField L).cupUntwist (red.extendField L).smooth).rep m =
      Untwist.sub (extendSpace (G.scalarBarH_extends L)
        ((height red G.cupAction).space (2*m))) := by
  rw [bar_height, height_space (G.scalarBarH_extends L) (G.scalarBarH_coaction L) d red]

theorem tate_height_base (red : G.Reductive) (m : ℤ) :
    d.W ((G.extendField L).tateUntwist (red.extendField L).smooth).rep m =
      Untwist.sub (extendSpace (G.scalarT_extends L)
        ((height red G.tateAction).space (2*m))) := by
  rw [tate_height, height_space (G.scalarT_extends L) (G.scalarT_coaction L) d red]

end PhaseTwo.FrobeniusAction
