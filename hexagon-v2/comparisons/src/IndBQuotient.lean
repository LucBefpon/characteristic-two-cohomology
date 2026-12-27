import IndBDescent
import CharTwo.VertexClosedImmersion
import CharTwo.VertexSchemeLattice

/-!
The coset quotient and contracted product are constructed separately.
The latter is the quotient of pairs (g,t) by (g,t) ↦ (g b⁻¹,χ(b)t).
Both have descent over test algebras even when the subgroup is nonreduced.
-/
noncomputable section
namespace IndB
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

namespace Presentation

/-- Morphisms on all affine tests over R. -/
structure Arrow (P Q : Presentation K) (R : Type) [CommRing R] [Algebra K R] where
  app : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → P.Space S → Q.Space S
  natural : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : R →ₐ[K] S) (u : S →ₐ[K] T) (p : P.Space S),
    (app f p).res u = app (u.comp f) (p.res u)

variable {P Q : Presentation K}

theorem Arrow.ext {a b : Arrow P Q R}
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (x : P.Obj S),
      a.app f (P.proj x) = b.app f (P.proj x)) : a = b := by
  have e : @a.app = @b.app := by
    funext S _ _ f q
    obtain ⟨T,_,_,i,hi,x,hx⟩ := q.represented
    apply Space.res_injective hi
    change (a.app f q).res i = (b.app f q).res i
    rw [a.natural,b.natural,hx,h]
  cases a
  cases b
  cases e
  rfl

/-- Data on representatives for defining a morphism of quotients. -/
structure Rule (P Q : Presentation K) (R : Type) [CommRing R] [Algebra K R] where
  run : ∀ {S : Type} [CommRing S] [Algebra K S], (R →ₐ[K] S) → P.Obj S → Q.Obj S
  respects : ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) {x y : P.Obj S},
    P.rel x y → Q.rel (run f x) (run f y)
  natural : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : R →ₐ[K] S) (u : S →ₐ[K] T) (x : P.Obj S),
    Q.map u (run f x) = run (u.comp f) (P.map u x)

namespace Rule
variable (a : Rule P Q R)

theorem exists_image (f : R →ₐ[K] S) (q : P.Space S) :
    ∃! z : Q.Space S, ∀ {T : Type} [CommRing T] [Algebra K T] (u : S →ₐ[K] T)
      (x : P.Obj T), q.has u x → z.res u = Q.proj (a.run (u.comp f) x) := by
  refine q.evaluate (Q := Q) (fun u x => Q.proj (a.run (u.comp f) x)) ?_ ?_
  · intro T _ _ u x y h
    exact proj_eq.mpr (a.respects _ h)
  intro T U _ _ _ _ u v x
  rw [proj_res,a.natural]
  rfl

def descend : Arrow P Q R where
  app f q := (a.exists_image f q).exists.choose
  natural f u q := by
    refine (a.exists_image (u.comp f) (q.res u)).unique ?_
      (a.exists_image _ _).exists.choose_spec
    intro T _ _ v x hx
    exact (a.exists_image f q).exists.choose_spec (v.comp u) x hx

theorem descend_proj (f : R →ₐ[K] S) (x : P.Obj S) :
    a.descend.app f (P.proj x) = Q.proj (a.run f x) :=
  (a.exists_image f (P.proj x)).exists.choose_spec (AlgHom.id K S) x (proj_has x)

end Rule
end Presentation

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {D : AffineGroup K B} {j : D.Hom G}
  (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)

include hj in
/-- The group element carrying one frame to another descends uniquely
because the subgroup is closed. -/
theorem move_descend {i : R →ₐ[K] S} (hi : Cover i) {g g' : G.Point R} {b : D.Point S}
    (e : Point.extend i g' = Point.extend i g * (j.point b)⁻¹) :
    ∃ c : D.Point R, g' = g * (j.point c)⁻¹ ∧ Point.extend i c = b := by
  have h : Point.extend i (g'⁻¹ * g) = j.point b := by
    rw [map_mul,map_inv,e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  have hm : g'⁻¹ * g ∈ (j.point (R := R)).range := by
    apply (hj.points _).mpr
    intro a ha
    apply hi.injective
    change i ((g'⁻¹ * g).eval a) = i 0
    rw [map_zero]
    change (Point.extend i (g'⁻¹ * g)).eval a = 0
    rw [h,Hom.point_eval,show j.pull a = 0 from ha,map_zero]
  obtain ⟨c,hc⟩ := hm
  refine ⟨c,?_,hj.injective ?_⟩
  · rw [hc,mul_inv_rev,inv_inv,←mul_assoc,mul_inv_cancel,one_mul]
  change Point.extend i (j.point c) = j.point b
  rw [hc,h]

theorem char_map (i : R →ₐ[K] S) (b : D.Point R) :
    i (χ.hom R b : R) = (χ.hom S (Point.extend i b) : S) :=
  (congrArg Units.val (χ.natural i b)).symm

/-- Right cosets of the closed subgroup, with local lifts allowed. -/
def cosets : Presentation K where
  Obj R := G.Point R
  map i := Point.extend i
  map_id _ := rfl
  map_comp _ _ _ := rfl
  rel x y := ∃ b, y = x * (j.point b)⁻¹
  equiv := by
    intro R _ _
    constructor
    · intro x
      exact ⟨1,by rw [map_one,inv_one,mul_one]⟩
    · rintro x _ ⟨b,rfl⟩
      exact ⟨b⁻¹,by rw [map_inv,inv_inv,inv_mul_cancel_right]⟩
    rintro x _ _ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact ⟨c*b,by rw [map_mul,mul_inv_rev,mul_assoc]⟩
  preserves := by
    rintro R S _ _ _ _ i x _ ⟨b,rfl⟩
    exact ⟨Point.extend i b,by rw [map_mul,map_inv]; rfl⟩
  detects := by
    rintro R S _ _ _ _ i hi x y ⟨b,e⟩
    obtain ⟨c,h,_⟩ := move_descend hj hi e
    exact ⟨c,h⟩

/-- Contracted product of G with the character line, before imposing any
condition on a section. The action is on pairs, not on functions. -/
def bundle : Presentation K where
  Obj R := G.Point R × R
  map i x := (Point.extend i x.1,i x.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  rel {R} _ _ x y := ∃ b, y.1 = x.1 * (j.point b)⁻¹ ∧ y.2 = (χ.hom R b : R) * x.2
  equiv := by
    intro R _ _
    constructor
    · intro x
      exact ⟨1,by rw [map_one,inv_one,mul_one],by rw [map_one,Units.val_one,one_mul]⟩
    · rintro x y ⟨b,hg,ht⟩
      refine ⟨b⁻¹,by rw [hg,map_inv,inv_inv,inv_mul_cancel_right],?_⟩
      rw [ht,map_inv,←mul_assoc,Units.inv_mul,one_mul]
    rintro x y z ⟨b,hg,ht⟩ ⟨c,hg',ht'⟩
    exact ⟨c*b,by rw [hg',hg,map_mul,mul_inv_rev,mul_assoc],
      by rw [ht',ht,map_mul,Units.val_mul,mul_assoc]⟩
  preserves := by
    rintro R S _ _ _ _ i x y ⟨b,hg,ht⟩
    refine ⟨Point.extend i b,?_,?_⟩
    · change Point.extend i y.1 = _
      rw [hg,map_mul,map_inv]
      rfl
    change i y.2 = _
    rw [ht,map_mul,char_map]
  detects := by
    rintro R S _ _ _ _ i hi x y ⟨b,hg,ht⟩
    obtain ⟨c,hc,rfl⟩ := move_descend hj hi hg
    refine ⟨c,hc,hi.injective ?_⟩
    rw [map_mul,char_map]
    exact ht


abbrev FlagSpace (R : Type) [CommRing R] [Algebra K R] :=
  (cosets hj).Space R

abbrev Total (R : Type) [CommRing R] [Algebra K R] :=
  (bundle hj χ).Space R

def flag (g : G.Point R) : FlagSpace hj R := (cosets hj).proj g

def frame (g : G.Point R) (t : R) : Total hj χ R := (bundle hj χ).proj (g,t)

theorem flag_res (g : G.Point R) (i : R →ₐ[K] S) :
    (flag hj g).res i = flag hj (Point.extend i g) :=
  Presentation.proj_res (P := cosets hj) _ _

theorem frame_res (g : G.Point R) (t : R) (i : R →ₐ[K] S) :
    (frame hj χ g t).res i = frame hj χ (Point.extend i g) (i t) :=
  Presentation.proj_res (P := bundle hj χ) _ _

theorem flag_eq (g g' : G.Point R) :
    flag hj g = flag hj g' ↔ ∃ b, g' = g * (j.point b)⁻¹ :=
  Presentation.proj_eq (P := cosets hj) (x := g) (y := g')

theorem frame_eq (g g' : G.Point R) (t t' : R) :
    frame hj χ g t = frame hj χ g' t' ↔
      ∃ b, g' = g * (j.point b)⁻¹ ∧ t' = (χ.hom R b : R) * t :=
  Presentation.proj_eq (P := bundle hj χ) (x := (g,t)) (y := (g',t'))

theorem change_frame (g : G.Point R) (t : R) (b : D.Point R) :
    frame hj χ (g * (j.point b)⁻¹) ((χ.hom R b : R) * t) = frame hj χ g t :=
  ((frame_eq hj χ _ _ _ _).mpr ⟨b,rfl,rfl⟩).symm

theorem frame_injective (g : G.Point R) : Function.Injective (frame hj χ g) := by
  intro s t e
  obtain ⟨b,hb,ht⟩ := (frame_eq hj χ _ _ _ _).mp e
  have h : b = 1 := hj.injective (by
    rw [map_one]
    exact inv_eq_one.mp (mul_left_cancel (hb.symm.trans (mul_one g).symm)))
  rw [ht,h,map_one,Units.val_one,one_mul]

def projectionRule : Presentation.Rule (bundle hj χ) (cosets hj) K where
  run _ x := x.1
  respects := by
    rintro S _ _ f x y ⟨b,hb,_⟩
    exact ⟨b,hb⟩
  natural _ _ _ := rfl

def π (y : Total hj χ R) : FlagSpace hj R :=
  (projectionRule hj χ).descend.app (Algebra.ofId K R) y

theorem π_frame (g : G.Point R) (t : R) : π hj χ (frame hj χ g t) = flag hj g :=
  (projectionRule hj χ).descend_proj _ (g,t)

theorem π_res (y : Total hj χ R) (i : R →ₐ[K] S) :
    (π hj χ y).res i = π hj χ (y.res i) := by
  have he : i.comp (Algebra.ofId K R) = Algebra.ofId K S :=
    AlgHom.ext (fun k => i.commutes k)
  rw [π,π,Presentation.Arrow.natural,he]

theorem frame_local (g u : G.Point R) (z : R) (e : flag hj u = flag hj g) :
    ∃ t, frame hj χ u z = frame hj χ g t := by
  obtain ⟨b,hb⟩ := (flag_eq hj u g).mp e
  exact ⟨_,(frame_eq hj χ u g z _).mpr ⟨b,hb,rfl⟩⟩

/-- The pullback of the projection to G is the affine line. In particular,
a point over a split coset has a unique scalar in the specified frame,
even if it was originally presented over a cover only. -/
theorem trivialize (g : G.Point R) (y : Total hj χ R) (hy : π hj χ y = flag hj g) :
    ∃! t : R, y = frame hj χ g t := by
  obtain ⟨S,_,_,i,hi,x,hx⟩ := y.represented
  have he := congrArg (fun q : FlagSpace hj R => q.res i) hy
  change (π hj χ y).res i = (flag hj g).res i at he
  rw [π_res,hx,flag_res] at he
  change π hj χ (frame hj χ x.1 x.2) = _ at he
  rw [π_frame] at he
  obtain ⟨t,ht⟩ := frame_local hj χ _ _ x.2 he
  have h : y.res i = frame hj χ (Point.extend i g) t := hx.trans ht
  have hc : ∀ {U : Type} [CommRing U] [Algebra K U] (u v : S →ₐ[K] U),
      u.comp i = v.comp i → u t = v t := by
    intro U _ _ u v e
    have hu : (y.res i).res u = (y.res i).res v := by
      rw [Presentation.Space.res_comp,Presentation.Space.res_comp,e]
    rw [h,frame_res,frame_res] at hu
    have hw : Point.extend u (Point.extend i g) = Point.extend v (Point.extend i g) :=
      congrArg (fun f : R →ₐ[K] U => Point.extend f g) e
    rw [hw] at hu
    exact frame_injective hj χ _ hu
  obtain ⟨r,hr,_⟩ := scalar_descend hi t hc
  have h' : y = frame hj χ g r := by
    apply Presentation.Space.res_injective hi
    change y.res i = (frame hj χ g r).res i
    rw [frame_res,hr,h]
  exact ⟨r,h',fun _ e => frame_injective hj χ g (e.symm.trans h')⟩

def trivialization (g : G.Point R) : R ≃ {y : Total hj χ R // π hj χ y = flag hj g} :=
  Equiv.ofBijective (fun t => ⟨frame hj χ g t,π_frame hj χ g t⟩)
    ⟨fun _ _ h => frame_injective hj χ g (congrArg Subtype.val h),by
      intro y
      obtain ⟨r,hr,_⟩ := trivialize hj χ g y.val y.property
      exact ⟨r,Subtype.ext hr.symm⟩⟩

#print axioms flag_eq
#print axioms change_frame
#print axioms trivialize
#print axioms trivialization

end IndB
