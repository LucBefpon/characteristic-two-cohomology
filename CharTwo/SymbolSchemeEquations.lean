import CharTwo.SymbolSchemeBorel

/-!
# Borel subgroups given by equations

A subgroup is specified by an ideal and its zero groups. Reducedness
and connectedness are tests in the quotient ring. Solvability may be
checked separately on each group, without a bound supplied as input.
The order tests all algebras, equivalently reverse inclusion of ideals.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A} {D : AffineGroup K B}

namespace SubgroupEquations
variable {U V : G.SubgroupEquations}

def Contained (U V : G.SubgroupEquations) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S], U.points S ≤ V.points S

theorem contained_iff : U.Contained V ↔ V.ideal ≤ U.ideal := by
  constructor
  · intro h a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((V.test _ _).mp (h _ U.universal) ha)
  intro h S _ _ x hx
  exact (V.test S x).mpr (h.trans ((U.test S x).mp hx))

theorem ext (he : U.ideal = V.ideal) : U = V := by
  have e : U.points = V.points := funext fun S => funext fun _ => funext fun _ =>
    le_antisymm (contained_iff.mpr he.ge S) (contained_iff.mpr he.le S)
  cases U
  cases V
  cases he
  cases e
  rfl

def ClosedSolvable (U : G.SubgroupEquations) : Prop :=
  IsReduced U.Coord ∧ (∀ e : U.Coord, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S], Group.IsSolvable (U.points S)

def SchemeBorel (U : G.SubgroupEquations) : Prop :=
  U.ClosedSolvable ∧ ∀ V : G.SubgroupEquations, V.ClosedSolvable → U.Contained V → V = U

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem closedSolvable_iff (U : G.SubgroupEquations) :
    U.ClosedSolvable ↔ U.incl.ClosedSolvable := by
  let := U.immersion.finite_type
  constructor
  · rintro ⟨hr,hc,hs⟩
    refine ⟨U.immersion,hr,hc,(schemeSolvable_iff_pointwise U.scheme.separating_of_reduced).mpr ?_⟩
    intro S _ _
    apply (U.immersion.solvable_range_iff S).mpr
    rw [U.range]
    exact hs S
  intro h
  let := h.reduced
  refine ⟨h.reduced,h.connected,fun S _ _ => ?_⟩
  rw [←U.range]
  exact (U.immersion.solvable_range_iff S).mp
    ((schemeSolvable_iff_pointwise U.scheme.separating_of_reduced).mp h.solvable S)

theorem closedSolvable_iff_ground (U : G.SubgroupEquations) :
    U.ClosedSolvable ↔ IsReduced U.Coord ∧ G.SolvableConnected (U.points K) := by
  rw [U.closedSolvable_iff,←U.range]
  exact ⟨fun h => ⟨h.reduced,h.ground⟩,fun ⟨_,h⟩ => U.immersion.solvableConnected_iff.mpr h⟩

theorem contained_iff_ground [IsReduced U.Coord] :
    U.Contained V ↔ U.points K ≤ V.points K := by
  refine ⟨fun h => h K,fun h S _ _ => ?_⟩
  rw [←U.range,U.immersion.point_range,U.range]
  exact V.hull_le h S

theorem eq_iff_ground [IsReduced U.Coord] [IsReduced V.Coord] :
    U = V ↔ U.points K = V.points K := by
  refine ⟨fun h => h ▸ rfl,fun h => ext (le_antisymm ?_ ?_)⟩
  · exact contained_iff.mp (contained_iff_ground.mpr h.ge)
  exact contained_iff.mp (contained_iff_ground.mpr h.le)

theorem points_eq_hull (U : G.SubgroupEquations) [IsReduced U.Coord]
    (S : Type) [CommRing S] [Algebra K S] :
    U.points S = ((Hull.incl (U.points K)).point (R := S)).range := by
  rw [←U.range,U.immersion.point_range,U.range]

theorem schemeBorel_iff_ground (U : G.SubgroupEquations) :
    U.SchemeBorel ↔ IsReduced U.Coord ∧ G.Borel (U.points K) := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨hr,hs⟩ := U.closedSolvable_iff_ground.mp h
    refine ⟨hr,hs,fun H hH le => ?_⟩
    let := Hull.domain H hH.2.1
    have hc : (Hull.incl H).ClosedImmersion := Hull.onto H
    have e : hc.equations.points K = H := Hull.rational H hH.1
    have hv : hc.equations.ClosedSolvable := hc.equations.closedSolvable_iff_ground.mpr
      ⟨isReduced_of_injective hc.coordinateEquiv hc.coordinateEquiv.injective,by rw [e];exact hH⟩
    exact e.symm.trans (congrArg (fun W : G.SubgroupEquations => W.points K)
      (m _ hv (contained_iff_ground.mpr (by rw [e];exact le))))
  rintro ⟨hr,hb⟩
  refine ⟨U.closedSolvable_iff_ground.mpr ⟨hr,hb.1⟩,fun V h le => ?_⟩
  obtain ⟨hv,hs⟩ := V.closedSolvable_iff_ground.mp h
  exact eq_iff_ground.mpr (hb.2 _ hs (le K))

theorem schemeBorel_iff (U : G.SubgroupEquations) : U.SchemeBorel ↔ U.incl.SchemeBorel := by
  rw [U.schemeBorel_iff_ground,Hom.schemeBorel_iff,U.range,and_iff_right U.immersion]

end SubgroupEquations

theorem Hom.ClosedImmersion.schemeBorel_equations [IsAlgClosed K] [Algebra.FiniteType K A]
    {f : D.Hom G} (hf : f.ClosedImmersion) : hf.equations.SchemeBorel ↔ f.SchemeBorel := by
  rw [hf.equations.schemeBorel_iff_ground,Hom.schemeBorel_iff,and_iff_right hf]
  have h : IsReduced hf.equations.Coord ↔ IsReduced B :=
    ⟨fun _ => isReduced_of_injective hf.coordinateEquiv.symm hf.coordinateEquiv.symm.injective,
      fun _ => isReduced_of_injective hf.coordinateEquiv hf.coordinateEquiv.injective⟩
  exact and_congr h Iff.rfl

end
end CharTwo.AffineGroup
