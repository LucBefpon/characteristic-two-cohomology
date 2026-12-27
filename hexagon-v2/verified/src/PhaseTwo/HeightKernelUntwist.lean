import PhaseTwo.FrobeniusActionHeight
import PhaseTwo.HeightClosed
import PhaseTwo.FrobeniusActionHalf
import CharTwo.BarGradedRestrict

/-! # Untwist on the source of a restriction, using the subgroup action -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightField
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {L : AffineGroup K A} {G : AffineGroup K B}
    {X : G.AlgebraAction C} {Y : L.AlgebraAction D} {ι : L.Hom G}
    {F : L.Flag} {d : F.Data}


theorem along_factor (ι : L.Hom G) (hf : X.rep.FactorsFrobenius) :
    (X.alongHom ι).rep.FactorsFrobenius := by
  intro x f
  have e : (X.alongHom ι).rep.coeff f x = ι.pull (X.rep.coeff f x) := by
    apply Representation.dual_ext (K := K)
    intro u
    change (Dual.ofLin L u).lin _ = (ι.dual (Dual.ofLin L u)).lin (X.rep.coeff f x)
    rw [Representation.coeff_eval,Representation.coeff_eval,AlgebraAction.alongHom_action]
  rw [e]
  exact map_mem_squares ι.pull (hf x f)

theorem along_act (X : G.AlgebraAction C) (ι : L.Hom G) (g : L.Point K) (x : C) :
    (X.alongHom ι).act g x = X.act (ι.point g) x := by
  rw [AlgebraAction.act,AlgebraAction.alongHom_point,AlgebraAction.act]
  have he : ι.point (base C g) = base C (ι.point g) :=
    Point.ext (AlgHom.ext fun _ => rfl)
  rw [he]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem untwist_along (redL : L.Reductive) (s : G.Smooth) (ι : L.Hom G)
    (hf : X.rep.FactorsFrobenius) :
    (X.untwist s hf).alongHom ι = (X.alongHom ι).untwist redL.smooth (along_factor ι hf) := by
  suffices he : ∀ (U V : L.AlgebraAction (Untwist K C)),
      (∀ g, U.act g = V.act g) → U = V by
    apply he
    intro g
    apply AlgHom.ext
    intro x
    rw [along_act,AlgebraAction.untwist_act,AlgebraAction.untwist_act,along_act]
  intro U V h
  have e := AlgebraAction.ext_points (L.separating_of_smooth redL.smooth) h
  cases U
  cases V
  cases e
  rfl

theorem height_along (redL : L.Reductive) (s : G.Smooth) (ι : L.Hom G)
    (hf : X.rep.FactorsFrobenius) (d : F.Data) (m : ℤ) :
    d.W ((X.untwist s hf).alongHom ι).rep m =
      Untwist.sub ((half (height redL (X.alongHom ι))).space m) := by
  rw [untwist_along redL, d.untwist_height,half_space,height_closed redL _ d]


end
end PhaseTwo.HeightKernel
