import CharTwo.VertexOrbitOpenConclusion
import CharTwo.BarNervePowers

/-!
# A quotient with a retraction on its fibers

If the subgroup inclusion admits a homomorphic retraction, each coset
has a unique representative killed by the retraction. Local lifts
therefore descend. Over any affine base the pullback of the quotient
map is then a product with the subgroup, with its full universal property.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open Algebra.TensorProduct
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S W : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing W] [Algebra K W]
    {G : AffineGroup K A} {H : AffineGroup K B} {i : H.Hom G} {r : G.Hom H}
    {Q : Target K} {m : Morphism (groupFunctor G) Q}

theorem natural_point (i : H.Hom G) (l : R →ₐ[K] S) (x : H.Point R) :
    Point.extend l (i.point x) = i.point (Point.extend l x) := rfl

theorem point_comp (l : S →ₐ[K] W) (u : R →ₐ[K] S) (x : G.Point R) :
    Point.extend l (Point.extend u x) = Point.extend (l.comp u) x := rfl

theorem tensor_fppf [Algebra.FiniteType K B] (H : AffineGroup K B)
    (R : Type) [CommRing R] [Algebra K R] :
    Fppf (includeLeft : R →ₐ[K] R ⊗[K] B).toRingHom := by
  let : Algebra.FinitePresentation K B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let f : R ⊗[K] B →ₐ[R] R := Algebra.TensorProduct.lift (AlgHom.id R R)
    ((Algebra.ofId K R).comp H.ε) (fun _ _ => Commute.all _ _)
  change Fppf (algebraMap R (R ⊗[K] B))
  exact ⟨faithfullyFlat_algebraMap.mpr
    ⟨flat_of_free,pure_of_split f.toLinearMap (map_one f)⟩,
    RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.baseChange R)⟩

def Cosets (m : Morphism (groupFunctor G) Q) (i : H.Hom G) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (x y : G.Point R),
    m.app x = m.app y ↔ ∃ t : H.Point R, i.point t = x⁻¹ * y

def Section (i : H.Hom G) (r : G.Hom H) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (t : H.Point R), r.point (i.point t) = t

def normalizePoint (i : H.Hom G) (r : G.Hom H) (x : G.Point R) : G.Point R :=
  x * (i.point (r.point x))⁻¹

theorem normalize_congr (hc : Cosets m i) (hr : Section i r)
    {x y : G.Point R} (he : m.app x = m.app y) :
    normalizePoint i r x = normalizePoint i r y := by
  obtain ⟨t,ht⟩ := (hc x y).mp he
  have h : y = x * i.point t := by rw [ht,mul_inv_cancel_left]
  rw [h,normalizePoint,normalizePoint,map_mul,hr,map_mul,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel_right]

theorem descend_coset (hc : Cosets m i) (hr : Section i r)
    {u : R →ₐ[K] S} (hu : Fppf u.toRingHom)
    {q : Q.obj R} {x : G.Point S} (hx : Q.map u q = m.app x) :
    ∃ y : G.Point R, m.app y = q := by
  have hn {W : Type} [CommRing W] [Algebra K W] (l : S →ₐ[K] W) :
      Point.extend l (normalizePoint i r x) = normalizePoint i r (Point.extend l x) := by
    rw [normalizePoint,map_mul,map_inv,natural_point,natural_point]
    rfl
  obtain ⟨y,hy,_⟩ := (groupFunctor G).descent u hu (normalizePoint i r x)
    (fun a b he => by
      rw [show (groupFunctor G).map a _ = _ from hn a,
        show (groupFunctor G).map b _ = _ from hn b]
      apply normalize_congr hc hr
      change m.app ((groupFunctor G).map a x) = m.app ((groupFunctor G).map b x)
      rw [← m.nat,← m.nat,← hx,← Q.comp,← Q.comp,he])
  refine ⟨y,Q.injective u hu ?_⟩
  rw [m.nat,hy,hx,eq_comm,hc]
  exact ⟨(r.point x)⁻¹,by rw [map_inv,normalizePoint,inv_mul_cancel_left]⟩

theorem covered_coset [Algebra.FiniteType K B] (hc : Cosets m i) (hr : Section i r)
    (hs : ∀ {R : Type} [CommRing R] [Algebra K R] (q : Q.obj R),
      ∃ x : G.Point R, m.app x = q) : Covered m := by
  intro R _ _ q
  obtain ⟨x,rfl⟩ := hs q
  let u : R →ₐ[K] R ⊗[K] B := includeLeft
  let t : H.Point (R ⊗[K] B) := ⟨includeRight⟩
  let y := Point.extend u x * i.point t
  refine ⟨_,_,_,u,y,tensor_fppf H R,?_,?_⟩
  · rw [m.nat,hc]
    exact ⟨t,by change _ = (Point.extend u x)⁻¹ * (Point.extend u x * _)
                rw [inv_mul_cancel_left]⟩
  intro W _ _ l z hz
  rw [m.nat,hc] at hz
  obtain ⟨a,ha⟩ := hz
  let f := productMap l a.eval
  have hl : f.comp u = l := Bar.Nerve.product_left _ _
  have ht : Point.extend f t = a := Point.ext (Bar.Nerve.product_right _ _)
  refine ⟨f,⟨hl,?_⟩,?_⟩
  · change Point.extend f (Point.extend u x * i.point t) = z
    rw [map_mul,point_comp,hl,natural_point,ht,ha]
    exact mul_inv_cancel_left _ _
  rintro g ⟨hg,hz'⟩
  change Point.extend g (Point.extend u x * i.point t) = z at hz'
  rw [map_mul,point_comp,hg,natural_point] at hz'
  have he : i.point (Point.extend g t) = i.point a := by
    rw [ha,← hz']
    exact (inv_mul_cancel_left _ _).symm
  have h : Point.extend g t = a := (hr _).symm.trans ((congrArg r.point he).trans (hr _))
  exact Algebra.TensorProduct.ext (hg.trans hl.symm) (congrArg Point.eval (h.trans ht.symm))

end PhaseTwo.ManuscriptOrbit
