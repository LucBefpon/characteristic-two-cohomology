import IndBChartIdeal
import IndBOpenCell
import IndBSheaf
import IndBComparison

/-!
The affine atlas of the flag quotient. Each translated copy of U
is an open subfunctor: after any affine test q, it pulls back to the
open complement of a closed set defined by an ideal of q's base.
One finite family works on all test algebras.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  (i : U.Hom G) {j : D.Hom G} (hj : j.ClosedImmersion) (t : G.Point K)

def liftPoint (u : U.Point R) := base R t * i.point u

def chart (u : U.Point R) : FlagSpace hj R := flag hj (liftPoint i t u)

theorem lift_extend (u : U.Point R) (f : R →ₐ[K] S) :
    Point.extend f (liftPoint i t u) = liftPoint i t (Point.extend f u) := by
  unfold liftPoint
  rw [map_mul,extend_base]
  rfl

theorem chart_map (u : U.Point R) (f : R →ₐ[K] S) :
    (chart i hj t u).res f = chart i hj t (Point.extend f u) := by
  rw [chart,flag_res,lift_extend,chart]

variable {i} (h : OpenCell i j)

include h in
theorem chart_injective : Function.Injective (chart i hj t (R := R)) := by
  intro x y e
  obtain ⟨b,hb⟩ := (flag_eq hj _ _).mp e
  unfold liftPoint at hb
  rw [mul_assoc] at hb
  apply (h.unique (u := y) (v := x) (b := 1) (c := b⁻¹) ?_).1.symm
  rw [mult,mult,map_one,map_inv,mul_one]
  exact mul_left_cancel hb

include h in
theorem chart_descend (q : FlagSpace hj R) {f : R →ₐ[K] S} (hf : Cover f)
    (u : U.Point S) (e : q.res f = chart i hj t u) :
    ∃ v : U.Point R, q = chart i hj t v := by
  have he : OrbitOpen.Compatible f u.eval := by
    intro T _ _ a b hab
    have h' : chart i hj t (Point.extend a u) = chart i hj t (Point.extend b u) := by
      rw [←chart_map,←chart_map,←e,Presentation.Space.res_comp,Presentation.Space.res_comp,hab]
    exact congrArg Point.eval (chart_injective hj t h h')
  obtain ⟨p,hp,_⟩ := hf.descend u.eval he
  refine ⟨⟨p⟩,Presentation.Space.res_injective hf ?_⟩
  change q.res f = (chart i hj t ⟨p⟩).res f
  rw [chart_map,e,show Point.extend f (⟨p⟩ : U.Point R) = u from Point.ext hp]

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
  [Algebra.FiniteType K C]

theorem chart_image (q : FlagSpace hj R) :
    (∃ u : U.Point R, q = chart i hj t u) ↔ chartIdeal hj h t q = ⊤ := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [chart,chartIdeal_flag]
    apply (h.image ((base R t)⁻¹ * liftPoint i t u)).mp
    exact ⟨u,1,by rw [mult,map_one,mul_one,liftPoint,inv_mul_cancel_left]⟩
  intro he
  obtain ⟨S,_,_,f,hf,g,hg⟩ := q.represented
  change G.Point S at g
  change q.res f = flag hj g at hg
  have hy := chartIdeal_lift hj h t q f g hg
  rw [he,Ideal.map_top] at hy
  obtain ⟨u,b,hb⟩ := (h.image ((base S t)⁻¹*g)).mpr hy.symm
  apply chart_descend hj t h q hf u
  rw [hg]
  symm
  apply (flag_eq hj _ _).mpr
  refine ⟨b⁻¹,?_⟩
  rw [liftPoint,map_inv,inv_inv,mul_assoc,←mult,hb,mul_inv_cancel_left]

theorem chart_pullback (q : FlagSpace hj R) (f : R →ₐ[K] S) :
    (∃! u : U.Point S, q.res f = chart i hj t u) ↔
      (chartIdeal hj h t q).map f.toRingHom = ⊤ := by
  rw [←chartIdeal_map,←chart_image]
  exact ⟨fun z => z.exists,fun ⟨u,hu⟩ => ⟨u,hu,fun v hv =>
    chart_injective hj t h (hv.symm.trans hu)⟩⟩

end IndB.Cell

namespace IndB.Borel
open CharTwo CharTwo.AffineGroup Cell

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)

include red in
theorem open_cell : OpenCell d.upperInclusion (Hull.incl F.minus) :=
  ⟨cell_dense d red,cell_unique d red,cell_domain d,Hull.separating _,Hull.separating _⟩

/-- The charts have affine coordinate ring Hull.Coord d.upperGroup.
The cover and open-immersion tests are statements on all affine points,
without a chosen lift or a flag-scheme hypothesis. -/
theorem flag_atlas :
    Sheaf (cosets (closed F)) ∧
    (∃ L : Finset (G.Point K), ∀ {R : Type} [CommRing R] [Algebra K R]
      (q : FlagSpace (closed F) R), (⨆ t ∈ L, chartIdeal (closed F) (open_cell d red) t q) = ⊤) ∧
    ∀ (t : G.Point K) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
      (q : FlagSpace (closed F) R) (f : R →ₐ[K] S),
        (∃! u : d.upperScheme.Point S, q.res f = chart d.upperInclusion (closed F) t u) ↔
          (chartIdeal (closed F) (open_cell d red) t q).map f.toRingHom = ⊤ := by
  refine ⟨flag_sheaf _,cover (closed F) (open_cell d red),?_⟩
  exact fun t _ _ _ _ _ _ => chart_pullback (closed F) t (open_cell d red)

#print axioms flag_atlas
end IndB.Borel
