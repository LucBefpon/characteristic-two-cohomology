import PhaseTwo.FrobeniusActionPoints
import PhaseTwo.FrobeniusActionFiltered
import PhaseTwo.HeightClosed

/-! # Comparison with the geometric height grading on an untwisted algebra -/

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

variable [Algebra.FiniteType K A] [IsAlgClosed K]
    {F : G.Flag} (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R)
    (hf : Representation.FactorsFrobenius X.rep)

theorem height_layers (m : ℤ) :
    (d.heightFiltration (X.untwist red.smooth hf)).space m =
      Untwist.sub ((half (height red X)).space m) := by
  rw [half_space,height_closed red X d]
  exact d.untwist_height X red.smooth hf m

def heightEquiv : Untwist K (half (height red X)).Gr ≃ₐ[K] d.GrW (X.untwist red.smooth hf) :=
  grEquiv (height_layers red d X hf)

theorem heightEquiv_term (m : ℤ) (x : (half (height red X)).space m) :
    heightEquiv red d X hf (Untwist.of K _ ((half (height red X)).term m x)) =
      d.leading (X.untwist red.smooth hf) m (Untwist.of K R x.val)
        (convert_mem (height_layers red d X hf) x) :=
  grEquiv_term (height_layers red d X hf) m x

theorem heightEquiv_grade (m : ℤ) (x : Untwist K (half (height red X)).Gr) :
    heightEquiv red d X hf x ∈ (d.heightFiltration (X.untwist red.smooth hf)).grade m ↔
      x ∈ Untwist.sub ((half (height red X)).grade m) :=
  grEquiv_grade (height_layers red d X hf) m x

theorem heightEquiv_rational
    {Y : G.AlgebraAction (half (height red X)).Gr}
    {W : G.AlgebraAction (d.GrW (X.untwist red.smooth hf))}
    (hg : Representation.FactorsFrobenius Y.rep)
    (hY : (half (height red X)).Induced X Y)
    (hW : (d.heightFiltration (X.untwist red.smooth hf)).Induced (X.untwist red.smooth hf) W) :
    RationalIso (Y.untwist red.smooth hg) W (heightEquiv red d X hf) :=
  grEquiv_rational (height_layers red d X hf) red.smooth hf hg hY hW

end PhaseTwo.FrobeniusAction
