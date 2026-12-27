import IndBAtlas

/-!
The total space has the pulled-back atlas with chart U × A¹.
The scalar transition on each overlap is a natural unit. Its cocycle
is proved on triple overlaps, with the order fixed before applying χ.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  (i : U.Hom G) {j : D.Hom G} (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)

def lineChart (t : G.Point K) (p : U.Point R × R) : Total hj χ R :=
  frame hj χ (liftPoint i t p.1) p.2

theorem lineChart_map (t : G.Point K) (p : U.Point R × R) (f : R →ₐ[K] S) :
    (lineChart i hj χ t p).res f =
      lineChart i hj χ t (Point.extend f p.1,f p.2) := by
  rw [lineChart,frame_res,lift_extend]
  rfl

theorem lineChart_π (t : G.Point K) (p : U.Point R × R) :
    π hj χ (lineChart i hj χ t p) = chart i hj t p.1 :=
  π_frame hj χ _ _

variable {i hj} {t t' t'' : G.Point K} {u v w : U.Point R}

/-- The unique element taking the first frame to the second. -/
def transition (e : chart i hj t u = chart i hj t' v) : D.Point R :=
  ((flag_eq hj _ _).mp e).choose

theorem transition_eq (e : chart i hj t u = chart i hj t' v) :
    liftPoint i t' v = liftPoint i t u * (j.point (transition e))⁻¹ :=
  ((flag_eq hj _ _).mp e).choose_spec

theorem transition_unique (e : chart i hj t u = chart i hj t' v) (b : D.Point R)
    (hb : liftPoint i t' v = liftPoint i t u * (j.point b)⁻¹) : transition e = b :=
  hj.injective (inv_injective (mul_left_cancel ((transition_eq e).symm.trans hb)))

def transitionUnit (e : chart i hj t u = chart i hj t' v) := χ.hom R (transition e)

theorem transition_formula (e : chart i hj t u = chart i hj t' v) (r s : R) :
    lineChart i hj χ t (u,r) = lineChart i hj χ t' (v,s) ↔
      s = (transitionUnit χ e : R)*r := by
  constructor
  · intro he
    obtain ⟨b,hb,hs⟩ := (frame_eq hj χ (liftPoint i t u) (liftPoint i t' v) r s).mp he
    rw [transitionUnit,transition_unique e b hb]
    exact hs
  exact fun hs => (frame_eq hj χ _ _ _ _).mpr ⟨transition e,transition_eq e,hs⟩

theorem transition_id (u : U.Point R) (t : G.Point K) (i : U.Hom G) (hj : j.ClosedImmersion) :
    transitionUnit χ (rfl : chart i hj t u = _) = 1 := by
  unfold transitionUnit
  rw [transition_unique _ (1 : D.Point R) (by rw [map_one,inv_one,mul_one]),map_one]

theorem transition_cocycle (e : chart i hj t u = chart i hj t' v)
    (e' : chart i hj t' v = chart i hj t'' w) :
    transitionUnit χ (e.trans e') = transitionUnit χ e' * transitionUnit χ e := by
  have ht : transition (e.trans e') = transition e' * transition e := by
    apply transition_unique
    rw [map_mul,mul_inv_rev,←mul_assoc,←transition_eq e,←transition_eq e']
  rw [transitionUnit,ht,map_mul]
  rfl

theorem chart_overlap (e : chart i hj t u = chart i hj t' v) (f : R →ₐ[K] S) :
    chart i hj t (Point.extend f u) = chart i hj t' (Point.extend f v) := by
  rw [←chart_map,←chart_map,e]

theorem transition_natural (e : chart i hj t u = chart i hj t' v) (f : R →ₐ[K] S) :
    transitionUnit χ (chart_overlap e f) =
      Units.map f.toRingHom.toMonoidHom (transitionUnit χ e) := by
  have ht : transition (chart_overlap e f) = Point.extend f (transition e) := by
    apply transition_unique
    rw [←lift_extend,←lift_extend,transition_eq e,map_mul,map_inv]
    rfl
  rw [transitionUnit,ht]
  exact χ.natural f _

variable (hj) (h : OpenCell i j)

include h in
theorem lineChart_injective (t : G.Point K) :
    Function.Injective (lineChart i hj χ t (R := R)) := by
  rintro ⟨u,r⟩ ⟨v,s⟩ e
  have hw := congrArg (π hj χ) e
  rw [lineChart_π,lineChart_π] at hw
  have huv : u = v := chart_injective hj t h hw
  subst v
  exact Prod.ext rfl (frame_injective hj χ (liftPoint i t u) e)

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  [Algebra.FiniteType K C]

theorem line_pullback (t : G.Point K) (z : Total hj χ R) (f : R →ₐ[K] S) :
    (∃! p : U.Point S × S, z.res f = lineChart i hj χ t p) ↔
      (chartIdeal hj h t (π hj χ z)).map f.toRingHom = ⊤ := by
  rw [←chart_pullback,π_res]
  constructor
  · rintro ⟨p,hp,_⟩
    have he : π hj χ (z.res f) = chart i hj t p.1 := by rw [hp,lineChart_π]
    exact ⟨_,he,fun _ hv => chart_injective hj t h (hv.symm.trans he)⟩
  rintro ⟨u,hu,_⟩
  obtain ⟨r,hr,_⟩ := trivialize hj χ (liftPoint i t u) (z.res f) hu
  refine ⟨(u,r),hr,?_⟩
  exact fun y hy => lineChart_injective hj χ h t (hy.symm.trans hr)

end IndB.Cell

namespace IndB.Borel
open CharTwo CharTwo.AffineGroup Cell

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

theorem line_atlas (a : F.P) :
    Sheaf (bundle (closed F) (d.lowerCharacter red a)) ∧
    ∀ (t : G.Point K) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (z : Total (closed F) (d.lowerCharacter red a) R) (f : R →ₐ[K] S),
        (∃! p : d.upperScheme.Point S × S, z.res f =
          lineChart d.upperInclusion (closed F) (d.lowerCharacter red a) t p) ↔
            (chartIdeal (closed F) (open_cell d red) t (π (closed F)
              (d.lowerCharacter red a) z)).map f.toRingHom = ⊤ := by
  refine ⟨line_sheaf _ _,?_⟩
  intro t R S _ _ _ _ z f
  exact line_pullback (closed F) _ (open_cell d red) t z f

#print axioms line_atlas
#print axioms Cell.transition_formula
#print axioms Cell.transition_natural
#print axioms Cell.transition_cocycle
end IndB.Borel
