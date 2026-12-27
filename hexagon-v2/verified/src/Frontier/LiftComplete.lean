import Frontier.LiftOrders
import Frontier.LiftCorrection
import Frontier.LiftSolution

/-! # Full recovery of the second page in the dimension equality case -/
namespace Frontier.Lift
set_option autoImplicit false

namespace Presentation
variable {P R A C : Type} [AddCommGroup P] [CommRing R] [CommRing A] [CommRing C]
  {Y : Presentation P R A C} (g : Y.Compatible)
include g

theorem factor_zero : ∀ r, Y.u r = 0 → Y.v r = 0 := by
  apply g.graded Y.v.toAddMonoidHom.ker
  intro n x hx hz
  have early := (g.earlyZero (Orders.actual_cycle g.good hx)).mp
      ((g.represents hx).symm.trans hz)
  exact g.actualZero (Orders.early_hit g.good hx.1 early)

theorem no_later (h : ∀ r, Y.u r = 0 ↔ Y.v r = 0) :
    ∀ n x, Y.X.Hit n x → Y.X.Early n x := by
  intro n x hhit
  have actual := Orders.hit_actual g.good hhit
  have hz := (h _).mpr (g.actualZero hhit)
  apply (g.earlyZero (Orders.actual_cycle g.good actual)).mp
  exact (g.represents actual).symm.trans hz

theorem full (van : ∀ n x, Y.X.Hit n x → Y.X.Early n x) : Function.Surjective Y.u := by
  apply g.spanning Y.u.toAddMonoidHom.range
  intro n x hx
  exact ⟨Y.mark n x, g.represents (Orders.actual_of_cycle g.good van hx)⟩

end Presentation

theorem recovery : recoveryStatement := by
  intro P R A C _ _ _ _ _ _ Y d g ha hc
  obtain ⟨h,⟨s,hs,eq,_⟩,domain⟩ := comparison R A C Y.u Y.v d
      g.onto (Presentation.factor_zero g) g.squares ha hc
  have vanish := Presentation.no_later g h
  have onto : Function.Surjective s := by
    intro a
    obtain ⟨r,hr⟩ := Presentation.full g vanish a
    exact ⟨Y.v r,(eq r).trans hr⟩
  refine ⟨fun n x => ⟨Orders.actual_of_cycle g.good vanish, Orders.actual_cycle g.good⟩,
    ?_,⟨RingEquiv.ofBijective s ⟨hs,onto⟩,eq⟩,domain⟩
  intro n x
  exact ⟨fun hhit => ⟨hhit.1,vanish n x hhit⟩,
    fun he => Orders.early_hit g.good he.1 he.2⟩

end Frontier.Lift
