import TargetBridgeAffineMap

/-! An affine neighborhood gives a test through the stalk with an
injective map at the closed point, even for a nonreduced space. -/
namespace TargetBridge.Chart
open TopologicalSpace PrimeSpectrum LRS IsLocalRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K R Y : Type} [Field K] [CommRing R] [Algebra K R] [TopologicalSpace Y]
    {P : LRS K Y} {U : Opens Y} (c : Chart P R U) (x : U)

def probe : Hom (Spec K (P.stalk x.val)) P := c.fromSpec (c.eval x)

theorem probe_at : c.atTest (c.eval x) (closedPoint (P.stalk x.val)) = x := by
  have e : comap (c.eval x).toRingHom (closedPoint (P.stalk x.val)) = c.spec x := by
    apply PrimeSpectrum.ext
    ext r
    change ¬IsUnit (c.eval x r) ↔ r ∈ (c.spec x).asIdeal
    rw [c.unit,not_not]
  exact (congrArg c.spec.symm e).trans (c.spec.symm_apply_apply x)

theorem probe_point : (c.probe x).pt (closedPoint (P.stalk x.val)) = x.val :=
  congrArg Subtype.val (c.probe_at x)

theorem probe_injective :
    Function.Injective ((c.probe x).map (closedPoint (P.stalk x.val))) := by
  let q := closedPoint (P.stalk x.val)
  let z := c.atTest (c.eval x) q
  let f := (c.probe x).map q
  intro s t e
  obtain ⟨a,b,hb,h⟩ := c.present z (s-t)
  have eq : f (s-t) = 0 := (map_sub f s t).trans (sub_eq_zero.mpr e)
  have hz : Chart.atCoord K q (c.eval x a) = 0 := by
    have k : f (c.eval z a) = Chart.atCoord K q (c.eval x a) := c.from_coord _ q a
    exact k.symm.trans ((congrArg f h.symm).trans ((map_mul f (s-t) (c.eval z b)).trans
      ((congrArg (· * f (c.eval z b)) eq).trans (zero_mul _))))
  obtain ⟨d,hd⟩ := (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal) (c.eval x a)).mp hz
  have hu : IsUnit d.val := not_not.mp d.property
  have ha : c.eval x a = 0 := hu.mul_left_cancel (hd.trans (mul_zero _).symm)
  have hk : c.eval z a = 0 := by
    rw [show z = x from c.probe_at x]
    exact ha
  exact sub_eq_zero.mp (((c.unit z b).mpr hb).mul_right_cancel
    (h.trans (hk.trans (zero_mul _).symm)))

#print axioms probe_point
#print axioms probe_injective

end
end TargetBridge.Chart
