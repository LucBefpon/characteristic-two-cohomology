import TargetBridgeCoordinates

/-! Test the given action at the generic stalk. This provides a direct
check of its pullback on sections using the equivariant open, without a
closed-point density argument or a separate hypothesis about rational maps. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen Char2Atlas QuotAtlas
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K R A L Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [Field L] [Algebra K L] [TopologicalSpace Y] [TopologicalSpace D]
    {P : LRS K Y} {M : LRS K D} {U : Set R} {i : Hom (openSpec K (zariski U)) P}
    (hi : i.IsOpenImmersion)

theorem LRS.Hom.IsOpenImmersion.fieldTest {y : Y} (m : y ∈ hi.image)
    (u : P.stalk y →ₐ[K] L) (hu : IsLocalHom u) :
    ∃ t : Test K U L, i.comp (asMap t) = fieldPoint u hu := by
  obtain ⟨x,rfl⟩ := m
  obtain ⟨f,_,e⟩ := hi.liftField x u hu
  obtain ⟨t,rfl⟩ := asMap_bijective.2 f
  exact ⟨t,e⟩

namespace Generic
variable (g : Generic P)

theorem field_local (u : g.E →ₐ[K] L) : IsLocalHom u := by
  constructor
  intro x hx
  exact isUnit_iff_ne_zero.mpr fun h => (isUnit_iff_ne_zero.mp hx)
    ((congrArg u h).trans (map_zero _))

def test (u : g.E →ₐ[K] L) : Hom (Spec K L) P :=
  fieldPoint (P := P) (y := g.η) u (g.field_local u)

theorem test_chart [PreirreducibleSpace Y] [∀ y, IsReduced (P.stalk y)]
    (h : LocallyFT P) (t : Y) (u : g.E →ₐ[K] L) :
    (g.chart h t).fromSpec (u.comp (g.T h t).val) = g.test u := by
  let m := generic_mem g.point (U := (h.nb t).dom) ⟨t,(h.nb t).mem⟩
  have e : u.comp (g.T h t).val = u.comp ((g.chart h t).eval ⟨g.η,m⟩) :=
    AlgHom.ext fun r => congrArg u (g.value h t ⟨t,(h.nb t).mem⟩ r).symm
  rw [e]
  exact (g.chart h t).field_point m u (g.field_local u)

variable [Algebra R g.E] (p : g.sheaf.Patch R hi.image)
    (hc : ∀ r, i.pull hi.image (p.coord r) = openSection K (preimage i.cont hi.image) r)

include hc in
theorem test_coord (t : Test K U L) (z : PrimeSpectrum L)
    (m : (i.comp (asMap t)).pt z ∈ hi.image) (r : R) :
    (i.comp (asMap t)).map z (P.germ m (p.coord r)) = Chart.atCoord K z (t.val r) := by
  have e := (i.pull_germ ((asMap t).pt z) m (p.coord r)).symm.trans
    (congrArg ((openSpec K (zariski U)).germ (U := preimage i.cont hi.image)
      (y := (asMap t).pt z) m) (hc r))
  exact (congrArg ((asMap t).map z) e).trans (Spec.map_coord t.val z r)

variable [IsScalarTower K R g.E] (ho : (hi.image : Set Y).Nonempty)

include hc ho in
theorem test_lift (u : g.E →ₐ[K] L) :
    ∃ t : Test K U L, i.comp (asMap t) = g.test u ∧
      t.val = u.comp (IsScalarTower.toAlgHom K R g.E) := by
  have m := generic_mem g.point ho
  obtain ⟨t,e⟩ := hi.fieldTest m u (g.field_local u)
  refine ⟨t,e,AlgHom.ext fun r => Spec.coord_ext K ?_⟩
  intro z
  have n : (i.comp (asMap t)).pt z ∈ hi.image := ⟨(asMap t).pt z,rfl⟩
  exact (g.test_coord hi p hc t z n r).symm.trans
    ((Hom.of_eq e z n m (p.coord r)).trans
      (congrArg (Chart.atCoord K z) (congrArg u (p.value ho r))))

variable {G : AffineGroup K A} {X : G.AlgebraAction R}
    {b : Binary P (Spec K A) M} {a : Hom M P}

include hc ho in
theorem field_action (he : Equivariant X b a i) (u v : g.E →ₐ[K] L) (s : G.Point L)
    (e : X.point (u.comp (IsScalarTower.toAlgHom K R g.E)) s =
      v.comp (IsScalarTower.toAlgHom K R g.E)) :
    a.comp (b.pair (g.test u) (Spec.map s.eval)) = g.test v := by
  obtain ⟨r,hr,er⟩ := g.test_lift hi p hc ho u
  obtain ⟨t,ht,et⟩ := g.test_lift hi p hc ho v
  obtain ⟨q,eq,hq⟩ := he.tests r s
  have h : q = t := Subtype.ext (eq.trans ((congrArg (fun f => X.point f s) er).trans
    (e.trans et.symm)))
  rw [hr,h,ht] at hq
  exact hq

#print axioms test_chart
#print axioms test_lift
#print axioms field_action

end Generic
end
end TargetBridge
