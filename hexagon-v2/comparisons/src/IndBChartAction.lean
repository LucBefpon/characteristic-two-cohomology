import IndBChartLinear

/-!
A coordinate description of the action on chart functions, with no
reference to the costandard module in the defining test. The action is
uniquely determined even when a translated point has no global chart.
-/
noncomputable section
namespace IndB.Cell.Atlas
open CharTwo CharTwo.AffineGroup Principal
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  {i : U.Hom G} {j : D.Hom G} {hj : j.ClosedImmersion}
  {L : Atlas i hj} {χ : D.NaturalCharacter}

def Transports (g : G.Point R) (x y : L.regular χ R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (t s : L.tags)
    (u v : U.Point S) (b : D.Point S),
    (Point.extend f g)⁻¹ * liftPoint i t.val u = liftPoint i s.val v * j.point b →
      eval f u (y.val t) = (↑((χ.hom S b)⁻¹) : S) * eval f v (x.val s)

theorem transports_translate (g : G.Point R) (z : H0 hj χ R) (L : Atlas i hj) :
    Transports g (L.readCharts z) (L.readCharts (H0.translate g z)) := by
  intro S _ _ f t s u v b e
  change eval f u (L.onChart (H0.translate g z) t) = _ * eval f v (L.onChart z s)
  rw [onChart_eval,onChart_eval,H0.translate_value,e,H0.right]

theorem Transports.eval_eq {g : G.Point R} {x y : L.regular χ R} (h : Transports g x y)
    (f : R →ₐ[K] S) (t : L.tags) (u : U.Point S) :
    eval f u (y.val t) = (H0.translate g (assemble x)).value f (liftPoint i t.val u) := by
  rw [H0.translate_value]
  let l := (Point.extend f g)⁻¹ * liftPoint i t.val u
  obtain ⟨s,hs,hh⟩ := L.refine (flag hj l)
  apply frame_injective hj χ l
  apply Principal.ext (line_sheaf hj χ) hs
  intro r
  obtain ⟨t',v,hv⟩ := hh r
  let a := loc K r.val
  rw [flag_res] at hv
  obtain ⟨b,hb⟩ := (flag_eq hj (Point.extend a l) (liftPoint i t'.val v)).mp hv
  have he : Point.extend a l = liftPoint i t'.val v * j.point b := by
    rw [hb,inv_mul_cancel_right]
  have he' : (Point.extend (a.comp f) g)⁻¹ * liftPoint i t.val (Point.extend a u) =
      liftPoint i t'.val v * j.point b := by
    unfold l at he
    rw [map_mul,map_inv,lift_extend] at he
    exact he
  change (frame hj χ l (eval f u (y.val t))).res a =
    (frame hj χ l ((assemble x).value f l)).res a
  rw [frame_res,frame_res,H0.natural,he,H0.right,L.assemble_eval]
  have hx : a (eval f u (y.val t)) = eval (a.comp f) (Point.extend a u) (y.val t) :=
    product_apply f u.eval a _
  rw [hx,h (a.comp f) t t' _ _ b he']

theorem transport_iff (g : G.Point R) (x y : L.regular χ R) :
    Transports g x y ↔ y = L.readCharts (H0.translate g (assemble x)) := by
  constructor
  · intro h
    apply Subtype.ext
    funext t
    change y.val t = L.onChart (H0.translate g (assemble x)) t
    rw [onChart,←h.eval_eq,eval_generic]
  intro h
  rw [h]
  have e : Transports g (L.readCharts (assemble x))
      (L.readCharts (H0.translate g (assemble x))) :=
    transports_translate g (assemble x) L
  rwa [L.read_assemble] at e

theorem transport_unique (g : G.Point R) (x : L.regular χ R) :
    ∃! y, Transports g x y := by
  simp only [transport_iff]
  exact ⟨_,rfl,fun _ h => h⟩

theorem transport_read (g : G.Point R) (x y : H0 hj χ R) (L : Atlas i hj) :
    Transports g (L.readCharts x) (L.readCharts y) ↔ y = H0.translate g x := by
  rw [transport_iff,L.assemble_read]
  exact (L.chartLinear χ R).injective.eq_iff

#print axioms transport_unique
#print axioms transport_read
end IndB.Cell.Atlas
