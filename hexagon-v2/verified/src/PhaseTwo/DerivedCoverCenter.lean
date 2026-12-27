import PhaseTwo.DerivedCoverCenterBound

/-!
# The closed subgroup scheme representing the center
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {R : Type} [CommRing R] [Algebra K R]

def centralIdeal (G : AffineGroup K A) : Ideal A := Ideal.span
  {a | ∃ (g : G.Point K) (b : A), a =
    (base A g * G.generic).eval b - (G.generic * base A g).eval b}

theorem central_test (sep : G.separating) (x : G.Point R) :
    x ∈ Subgroup.center (G.Point R) ↔ centralIdeal G ≤ RingHom.ker x.eval.toRingHom := by
  have he (g : G.Point K) (b : A) :
      x.eval ((base A g * G.generic).eval b - (G.generic * base A g).eval b) =
        (base R g * x).eval b - (x * base R g).eval b := by
    rw [map_sub]
    change (Point.extend x.eval (base A g * G.generic)).eval b -
      (Point.extend x.eval (G.generic * base A g)).eval b = _
    rw [map_mul,map_mul,extend_base,extend_generic]
  rw [centralIdeal,Ideal.span_le]
  constructor
  · rintro hx _ ⟨g,b,rfl⟩
    exact (he g b).trans (by rw [Subgroup.mem_center_iff.mp hx,sub_self])
  intro h
  apply central_of_base sep
  intro g
  apply Point.ext
  apply AlgHom.ext
  intro b
  exact sub_eq_zero.mp ((he g b).symm.trans (h ⟨g,b,rfl⟩))

def centerEquations (sep : G.separating) : G.SubgroupEquations where
  ideal := centralIdeal G
  points _ _ _ := Subgroup.center _
  test _ _ _ := central_test sep

theorem center_range (sep : G.separating) (R : Type) [CommRing R] [Algebra K R] :
    ((centerEquations sep).incl.point (R := R)).range = Subgroup.center (G.Point R) :=
  (centerEquations sep).range R

/-- On every test algebra the abstract center agrees with the functorial
scheme center. The extension test includes all further coefficient algebras. -/
theorem center_iff_geometric (sep : G.separating) (x : G.Point R) :
    x ∈ Subgroup.center (G.Point R) ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (f : R →ₐ[K] S),
        Point.extend f x ∈ Subgroup.center (G.Point S) :=
  ⟨fun h _ _ _ f => (centerEquations sep).extend f x h,fun h => h R (AlgHom.id K R)⟩

/-- A finite center as a group scheme, allowing nonreduced coefficients. -/
def FiniteCenter (G : AffineGroup K A) : Prop :=
  ∃ U : G.SubgroupEquations, Module.Finite K U.Coord ∧
    ∀ (S : Type) [CommRing S] [Algebra K S], (U.incl.point (R := S)).range =
      Subgroup.center (G.Point S)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem center_finite (red : G.Reductive) (hp : _root_.commutator (G.Point K) = ⊤) :
    Module.Finite K (centerEquations (G.separating_of_smooth red.smooth)).Coord := by
  let U := centerEquations (G.separating_of_smooth red.smooth)
  let := U.immersion.finite_type
  obtain ⟨_,_,h⟩ := center_bound red hp
  have hi : Algebra.IsIntegral K U.Coord := by
    constructor
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K U.ideal a
    exact (h U.Coord ⟨U.π⟩ U.universal).2 b
  exact Algebra.IsIntegral.finite

theorem finite_center (red : G.Reductive) (hp : _root_.commutator (G.Point K) = ⊤) :
    FiniteCenter G :=
  ⟨_,center_finite red hp,center_range _⟩

end
end PhaseTwo.DerivedCover

