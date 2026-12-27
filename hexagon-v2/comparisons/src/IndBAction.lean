import IndBSections

/-!
Left multiplication on the quotient and on the contracted product.
The action on sections is defined geometrically on all flags.
-/
noncomputable section
namespace IndB
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S T : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

namespace Presentation.Arrow
variable {P Q L : Presentation K}

def comp (b : Arrow Q L R) (a : Arrow P Q R) : Arrow P L R where
  app f q := b.app f (a.app f q)
  natural f u q := by rw [b.natural,a.natural]

def identity (P : Presentation K) (R : Type) [CommRing R] [Algebra K R] : Arrow P P R where
  app _ q := q
  natural _ _ _ := rfl

end Presentation.Arrow

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {D : AffineGroup K B} {j : D.Hom G}
  (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)

def baseRule (u : G.Point R) : Presentation.Rule (cosets hj) (cosets hj) R where
  run {S} _ _ f g := Point.extend f u * (show G.Point S from g)
  respects := by
    rintro S _ _ f x _ ⟨b,rfl⟩
    exact ⟨b,(mul_assoc _ _ _).symm⟩
  natural f i x := map_mul (Point.extend i) (Point.extend f u) x

def totalRule (u : G.Point R) : Presentation.Rule (bundle hj χ) (bundle hj χ) R where
  run f x := (Point.extend f u * x.1,x.2)
  respects := by
    rintro S _ _ f x y ⟨b,hg,ht⟩
    refine ⟨b,?_,ht⟩
    change Point.extend f u * y.1 = (Point.extend f u * x.1) * (j.point b)⁻¹
    exact (congrArg (Point.extend f u * ·) hg).trans (mul_assoc _ _ _).symm
  natural f i x := Prod.ext (map_mul (Point.extend i) (Point.extend f u) x.1) rfl

def leftBase (u : G.Point R) := (baseRule hj u).descend
def leftTotal (u : G.Point R) := (totalRule hj χ u).descend

theorem left_flag (u : G.Point R) (f : R →ₐ[K] S) (g : G.Point S) :
    (leftBase hj u).app f (flag hj g) = flag hj (Point.extend f u * g) :=
  (baseRule hj u).descend_proj f g

theorem left_frame (u : G.Point R) (f : R →ₐ[K] S) (g : G.Point S) (t : S) :
    (leftTotal hj χ u).app f (frame hj χ g t) =
      frame hj χ (Point.extend f u * g) t :=
  (totalRule hj χ u).descend_proj f (g,t)

theorem leftBase_one :
    leftBase hj (1 : G.Point R) = Presentation.Arrow.identity (cosets hj) R := by
  apply Presentation.Arrow.ext
  intro S _ _ f x
  change G.Point S at x
  exact (left_flag hj 1 f x).trans (congrArg (flag hj) ((congrArg (· * x)
    (map_one (Point.extend f (G := G)))).trans (one_mul _)))

theorem leftBase_mul (u v : G.Point R) :
    leftBase hj (u*v) = (leftBase hj u).comp (leftBase hj v) := by
  apply Presentation.Arrow.ext
  intro S _ _ f x
  change G.Point S at x
  change (leftBase hj _).app f (flag hj x) =
    (leftBase hj u).app f ((leftBase hj v).app f (flag hj x))
  rw [left_flag,left_flag,left_flag,map_mul,mul_assoc]

theorem leftTotal_one :
    leftTotal hj χ (1 : G.Point R) = Presentation.Arrow.identity (bundle hj χ) R := by
  apply Presentation.Arrow.ext
  intro S _ _ f x
  change G.Point S × S at x
  exact (left_frame hj χ 1 f x.1 x.2).trans (by
    rw [map_one,one_mul]
    rfl)

theorem leftTotal_mul (u v : G.Point R) :
    leftTotal hj χ (u*v) = (leftTotal hj χ u).comp (leftTotal hj χ v) := by
  apply Presentation.Arrow.ext
  intro S _ _ f x
  change G.Point S × S at x
  change (leftTotal hj χ _).app f (frame hj χ x.1 x.2) =
    (leftTotal hj χ u).app f ((leftTotal hj χ v).app f (frame hj χ x.1 x.2))
  rw [left_frame,left_frame,left_frame,map_mul,mul_assoc]

theorem π_left (u : G.Point R) (f : R →ₐ[K] S) (y : Total hj χ S) :
    π hj χ ((leftTotal hj χ u).app f y) = (leftBase hj u).app f (π hj χ y) := by
  obtain ⟨T,_,_,i,hi,x,hx⟩ := y.represented
  apply Presentation.Space.res_injective hi
  change (π hj χ _).res i = ((leftBase hj u).app f (π hj χ y)).res i
  rw [π_res,Presentation.Arrow.natural,Presentation.Arrow.natural,π_res,hx]
  change G.Point T × T at x
  change π hj χ ((leftTotal hj χ u).app _ (frame hj χ x.1 x.2)) =
    (leftBase hj u).app _ (π hj χ (frame hj χ x.1 x.2))
  rw [left_frame,π_frame,π_frame,left_flag]

namespace H0
variable {hj χ}

/-- Transport of a section by the linearization on the total space. -/
def translate (u : G.Point R) (s : H0 hj χ R) : H0 hj χ R where
  morphism := (leftTotal hj χ u).comp (s.morphism.comp (leftBase hj u⁻¹))
  section_eq := by
    intro S _ _ f q
    change π hj χ ((leftTotal hj χ u).app f (s.morphism.app f ((leftBase hj u⁻¹).app f q))) = q
    rw [π_left,s.section_eq]
    change ((leftBase hj u).comp (leftBase hj u⁻¹)).app f q = _
    rw [←leftBase_mul,mul_inv_cancel,leftBase_one]
    rfl

theorem translate_value (u : G.Point R) (s : H0 hj χ R) (f : R →ₐ[K] S) (g : G.Point S) :
    (translate u s).value f g = s.value f ((Point.extend f u)⁻¹ * g) := by
  apply frame_injective hj χ g
  rw [←in_frame]
  change (leftTotal hj χ u).app f (s.morphism.app f ((leftBase hj u⁻¹).app f (flag hj g))) = _
  rw [left_flag,map_inv,s.in_frame,left_frame,mul_inv_cancel_left]

theorem translate_one (s : H0 hj χ R) : translate 1 s = s := by
  apply ext
  intro S _ _ f g
  rw [translate_value,map_one,inv_one,one_mul]

theorem translate_mul (u v : G.Point R) (s : H0 hj χ R) :
    translate (u*v) s = translate u (translate v s) := by
  apply ext
  intro S _ _ f g
  rw [translate_value,translate_value,translate_value,map_mul,mul_inv_rev,mul_assoc]

def action (hj : j.ClosedImmersion) (χ : D.NaturalCharacter)
    (R : Type) [CommRing R] [Algebra K R] : G.Point R →* Module.End R (H0 hj χ R) where
  toFun u := {
    toFun := translate u
    map_add' s t := by
      apply ext
      intro S _ _ f g
      rw [translate_value,value_add,value_add,translate_value,translate_value]
    map_smul' r s := by
      apply ext
      intro S _ _ f g
      rw [translate_value,value_smul,value_smul,translate_value,RingHom.id_apply] }
  map_one' := LinearMap.ext translate_one
  map_mul' u v := LinearMap.ext (translate_mul u v)

theorem action_natural (u : G.Point R) (s : H0 hj χ R) (i : R →ₐ[K] S) :
    (action hj χ R u s).restrict i = action hj χ S (Point.extend i u) (s.restrict i) := by
  change (translate u s).restrict i = translate (Point.extend i u) (s.restrict i)
  apply ext
  intro T _ _ f g
  rw [restrict_value,translate_value,translate_value,restrict_value]
  rfl

end H0

#print axioms π_left
#print axioms H0.translate_value
#print axioms H0.action
#print axioms H0.action_natural

end IndB
