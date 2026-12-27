import PhaseTwo.ManuscriptOrbitTranslationTorus
import PhaseTwo.RepDChange

/-!
# Pulling back the full scheme centralizer

Invariance under this preimage is exactly pullback of a function on
the normalized lower orbit. Both the sources of the orbit maps and
the centralizing elements are lifted faithfully flat locally.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

def preimage (π : Y.Hom G) (U : G.SubgroupEquations) : Y.SubgroupEquations where
  ideal := Ideal.map π.pull U.ideal
  points R _ _ := (U.points R).comap π.point
  test R _ _ g := by
    rw [Subgroup.mem_comap,U.test,Ideal.map_le_iff_le_comap]
    rfl

def Fixed (j : D.Hom Y) (a : A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (g : Y.Point R) (d : D.Point R),
    (g*j.point d).eval a = g.eval a

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C]

def fiber (red : G.Reductive) (π : Y.Hom G) (x : Null G) :=
  preimage π ((G.involutionAction red.smooth).schemeStabilizer (atE red x))

omit [Algebra.FiniteType K A] in
theorem fiber_test (red : G.Reductive) (π : Y.Hom G) (x : Null G) (g : Y.Point R) :
    g ∈ ((fiber red π x).incl.point (R := R)).range ↔
      π.point g * base R (expPoint red x).val = base R (expPoint red x).val * π.point g := by
  rw [SubgroupEquations.range]
  change π.point g ∈ ((G.involutionAction red.smooth).schemeStabilizer (atE red x)).points R ↔ _
  rw [atE,involution_stabilizer_test,mul_inv_eq_iff_eq_mul]

omit [IsAlgClosed K] [CharP K 2] in
theorem lift_test (hπ : CentralIsogeny π) (g : G.Point R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (f : R →ₐ[K] S) (u : Y.Point S),
      Function.Injective f ∧ π.point u = Point.extend f g := by
  obtain ⟨S,_,_,f,u,hf,h⟩ := fppf_square (isogeny_fppf hπ) g.eval
  exact ⟨S,_,_,f,⟨u⟩,hf.injective,Point.ext h.square.symm⟩

theorem fixed_iff (red : G.Reductive) (hπ : CentralIsogeny π) (x : Null G) (a : A) :
    Fixed (fiber red π x).incl a ↔ ∃ c : orbit_normal red x, π.pull c.val = a := by
  constructor
  · intro h
    have hr : a ∈ π.pull.range := by
      apply (hπ.rightInvariants_eq _).mpr
      intro R _ _ g z hz
      obtain ⟨u,rfl⟩ := (fiber_test red π x z).mpr (by rw [hz,one_mul,mul_one])
      exact h R g u
    obtain ⟨b,rfl⟩ := hr
    refine ⟨⟨b,(invariant red x b).mpr ?_⟩,rfl⟩
    intro R _ _ z hz g
    obtain ⟨S,_,_,f,u,hf,hu⟩ := lift_test hπ z
    obtain ⟨T,_,_,e,v,he,hv⟩ := lift_test hπ (Point.extend f g)
    let u' := Point.extend e u
    have hu' : π.point u' = Point.extend e (Point.extend f z) :=
      congrArg (Point.extend e) hu
    have hm : u' ∈ ((fiber red π x).incl.point (R := T)).range := by
      rw [fiber_test,hu']
      have h' := congrArg (Point.extend e) (congrArg (Point.extend f) hz)
      simpa only [map_mul,extend_base] using h'
    obtain ⟨d,hd⟩ := hm
    have hh := h T v d
    rw [hd] at hh
    change (π.point (v * u')).eval b = (π.point v).eval b at hh
    rw [map_mul,hu',hv,← map_mul,← map_mul] at hh
    exact hf (he hh)
  rintro ⟨c,rfl⟩ R _ _ g d
  have hu := (fiber_test red π x ((fiber red π x).incl.point d)).mp ⟨d,rfl⟩
  change (π.point (g * (fiber red π x).incl.point d)).eval c.val = (π.point g).eval c.val
  rw [map_mul]
  exact (invariant red x _).mp c.property R _ hu _

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C] in
theorem point_base (π : Y.Hom G) (g : Y.Point K) :
    π.point (base R g) = base R (π.point g) := rfl

def inclusion (red : G.Reductive) (redY : Y.Reductive) (π : Y.Hom G)
    (x : Null G) (y : Null Y) (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    orbit_normal red x →ₐ[K] orbit_normal redY y :=
  (π.pull.comp (orbit_normal red x).val).codRestrict _ fun a => by
    refine (invariant redY y _).mpr ?_
    intro R _ _ z hz g
    have e := congrArg π.point hz
    rw [map_mul,map_mul,point_base,he] at e
    change (π.point (g*z)).eval a.val = (π.point g).eval a.val
    rw [map_mul]
    exact (invariant red x _).mp a.property R _ e _

theorem inclusion_injective (red : G.Reductive) (redY : Y.Reductive) (hπ : CentralIsogeny π)
    (x : Null G) (y : Null Y) (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    Function.Injective (inclusion red redY π x y he) :=
  fun _ _ eq => Subtype.ext (hπ.pull_injective (congrArg Subtype.val eq))

end PhaseTwo.ManuscriptOrbit.Translation
