import PhaseTwo.RepDSplit
import PhaseTwo.DerivedTorus

/-!
# Lifting commutators through a central isogeny

The map taking a commutator with a fixed point descends through the
isogeny in the second argument. This works over all test algebras.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}


open scoped commutatorElement

theorem commutator_shift {M : Type} [Group M] {c : M} (hc : c ∈ Subgroup.center M)
    (a x : M) : ⁅a,x*c⁆ = ⁅a,x⁆ := by
  rw [commutatorElement_def,commutatorElement_def,mul_inv_rev,← mul_assoc a x c,
    mul_assoc (a*x) c,← Subgroup.mem_center_iff.mp hc,← mul_assoc (a*x) a⁻¹ c,
    mul_assoc _ c (c⁻¹*x⁻¹),mul_inv_cancel_left]

theorem cover_commutator_lift (hπ : CentralIsogeny π) (u : L.Point K) (v : H.Point R) :
    ∃ z : L.Point R, π.point z = ⁅base R (π.point u),v⁆ := by
  let w := ⁅base B u,L.generic⁆
  have hr (b : B) : w.eval b ∈ π.pull.range := by
    apply (hπ.rightInvariants_eq _).mpr
    intro S _ _ x c hc
    change (Point.extend (x*c).eval w).eval b = (Point.extend x.eval w).eval b
    have he (y : L.Point S) : Point.extend y.eval w = ⁅base S u,y⁆ := by
      simp only [w,commutatorElement_def,map_mul,map_inv,extend_base,extend_generic]
    rw [he,he,commutator_shift (hπ.central S c hc)]
  let j := AlgEquiv.ofInjective π.pull hπ.pull_injective
  let a := j.symm.toAlgHom.comp (w.eval.codRestrict π.pull.range hr)
  let y : L.Point A := ⟨a⟩
  have hy : Point.extend π.pull y = w :=
    Point.ext (AlgHom.ext fun b => congrArg Subtype.val (j.apply_symm_apply
      (⟨w.eval b,hr b⟩ : π.pull.range)))
  have he : π.point y = ⁅base A (π.point u),H.generic⁆ := by
    have hi : Function.Injective (Point.extend (G := H) π.pull) := by
      intro a b hab
      exact Point.ext (AlgHom.ext fun t => hπ.pull_injective
        (congrArg (fun x => x.eval t) hab))
    apply hi
    change π.point (Point.extend π.pull y) = _
    rw [hy]
    simp only [w,commutatorElement_def,map_mul,map_inv,extend_base]
    rfl
  refine ⟨Point.extend v.eval y,?_⟩
  change Point.extend v.eval (π.point y) = _
  simp only [he,commutatorElement_def,map_mul,map_inv,extend_base,extend_generic]

end PhaseTwo.Rep
