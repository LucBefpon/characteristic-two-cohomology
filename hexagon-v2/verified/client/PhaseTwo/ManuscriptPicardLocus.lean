import PhaseTwo.ManuscriptPicardPower

/-!
# The reduced unipotent variety in arbitrary positive characteristic

We use the vanishing ideal on all field-valued unipotent points.
The resulting quotient is reduced. Its points over a reduced algebra
are exactly the elements of p-power order. Over other algebras we
continue to use the quotient, with its full set of equations.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

def ideal (p : ℕ) (G : AffineGroup K A) : Ideal A where
  carrier := {a | ∀ (L : Type) [Field L] [Algebra K L] (x : G.Point L), Power p x → x.eval a = 0}
  zero_mem' := fun _ _ _ x _ => map_zero _
  add_mem' := fun {_ _} ha hb L _ _ x hx => by rw [map_add,ha L x hx,hb L x hx,zero_add]
  smul_mem' := fun _ _ ha L _ _ x hx => by rw [smul_eq_mul,map_mul,ha L x hx,mul_zero]

abbrev Coord (p : ℕ) (G : AffineGroup K A) := A ⧸ ideal p G

abbrev restrict (p : ℕ) (G : AffineGroup K A) : A →ₐ[K] Coord p G :=
  Ideal.Quotient.mkₐ K (ideal p G)

theorem coord_reduced (p : ℕ) (G : AffineGroup K A) : IsReduced (Coord p G) := by
  constructor
  intro z hz
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) z
  obtain ⟨n,hn⟩ := hz
  rw [← map_pow] at hn
  have ha : a^n ∈ ideal p G := Ideal.Quotient.eq_zero_iff_mem.mp hn
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro L _ _ x hx
  exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow]; exact ha L x hx⟩

def point (g : Coord p G →ₐ[K] T) : G.Point T := ⟨g.comp (restrict p G)⟩

theorem point_eval (g : Coord p G →ₐ[K] T) (a : A) :
    (point g).eval a = g (restrict p G a) := rfl

theorem point_comp (e : R →ₐ[K] T) (g : Coord p G →ₐ[K] R) :
    point (e.comp g) = Point.extend e (point g) := rfl

theorem point_injective : Function.Injective (point (p := p) (G := G) (T := T)) := by
  intro g h he
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p G) x
  exact congrArg (fun z => z.eval a) he

def On (p : ℕ) (x : G.Point T) : Prop := ∃ g : Coord p G →ₐ[K] T, point g = x

theorem on_iff (p : ℕ) (x : G.Point T) :
    On p x ↔ ideal p G ≤ RingHom.ker x.eval.toRingHom := by
  constructor
  · rintro ⟨g,rfl⟩ a ha
    change g (restrict p G a) = 0
    rw [show restrict p G a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  intro h
  exact ⟨Ideal.Quotient.liftₐ _ x.eval (fun _ ha => h ha),rfl⟩

def toPoint {x : G.Point T} (h : On p x) : Coord p G →ₐ[K] T := h.choose

theorem point_toPoint {x : G.Point T} (h : On p x) : point (toPoint h) = x := h.choose_spec

theorem Power.on [IsReduced T] {x : G.Point T} (h : Power p x) : On p x := by
  apply (on_iff _ _).mpr
  intro a ha
  apply IsNilpotent.eq_zero
  exact geometric_nilpotent (K := K) (fun L _ _ _ j => ha L _ (h.extend j))

def identity (p : ℕ) (G : AffineGroup K A) : Coord p G →ₐ[K] K :=
  toPoint (Power.one (G := G) p).on

theorem point_identity (p : ℕ) (G : AffineGroup K A) :
    point (identity p G) = (1 : G.Point K) := point_toPoint _

def pull (p : ℕ) (π : H.Hom G) : Coord p G →ₐ[K] Coord p H :=
  Ideal.Quotient.liftₐ _ ((restrict p H).comp π.pull) (by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro L _ _ x hx
    exact ha L _ (hx.map π))

theorem pull_restrict (p : ℕ) (π : H.Hom G) (a : A) :
    pull p π (restrict p G a) = restrict p H (π.pull a) := rfl

theorem point_pull (g : Coord p H →ₐ[K] T) (π : H.Hom G) :
    point (g.comp (pull p π)) = π.point (point g) := rfl

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A]

theorem On.power {x : G.Point T} (h : On p x) : Power p x := by
  obtain ⟨n,hn⟩ := uniform p G
  let y := G.generic^(p^n : ℕ)
  have he (R : Type) [CommRing R] [Algebra K R] (g : G.Point R) :
      Point.extend g.eval y = g^(p^n : ℕ) := by
    rw [show y = _ from rfl,map_pow,extend_generic]
  refine ⟨n,Point.ext (AlgHom.ext fun a => ?_)⟩
  have ha : y.eval a - algebraMap K A (G.ε a) ∈ ideal p G := by
    intro L _ _ g hg
    rw [map_sub,g.eval.commutes,← Point.extend_eval,he,hn L g hg,Point.one_eval,sub_self]
  have hq : x.eval (y.eval a - algebraMap K A (G.ε a)) = 0 := (on_iff p x).mp h ha
  rw [map_sub,x.eval.commutes,← Point.extend_eval,he,sub_eq_zero] at hq
  exact hq

theorem point_power (g : Coord p G →ₐ[K] T) : Power p (point g) :=
  (show On p (point g) from ⟨g,rfl⟩).power

theorem reduced_points [IsReduced T] (x : G.Point T) : On p x ↔ Power p x :=
  ⟨On.power,Power.on⟩

end PhaseTwo.ManuscriptPicard.Unipotent
