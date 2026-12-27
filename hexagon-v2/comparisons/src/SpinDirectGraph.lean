import SpinDirectTarget
import SpinCliffordScheme

/-!
# The graph of special isometries and their normalized spinor action
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Direct
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ConcreteExamples
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open Clifford CharTwo.OrbitOpen
attribute [local instance] special_finite tensor_finiteType
variable [CharP K 2] [IsAlgClosed K]

abbrev ring (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :=
  Graph.ring (Hom.id (special K n alt))

abbrev group (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :=
  Graph.Y (Hom.id (special K n alt))

def π (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :
    (group K n alt).Hom (special K n alt) :=
  Graph.first (Hom.id (special K n alt))

theorem finite (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :
    Algebra.FiniteType K (ring K n alt) :=
  Closure.finite (Graph.both (Hom.id (special K n alt)))

attribute [local instance] finite

def linear (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n : ℕ) (alt : Bool) :
    Model (π K n alt) where
  rep _ _ _ := value.comp (Graph.second (Hom.id (special K n alt))).point
  natural _ _ := rfl
  realizes := Graph.realizes (Hom.id (special K n alt))

theorem isogeny (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hn : 0 < n)
    (he : alt = true → 2 ≤ n) : CentralIsogeny (π K n alt) ∧ (group K n alt).Reductive :=
  Graph.isogeny (Hom.id (special K n alt)) (reductive K hn he)

theorem faithful : Function.Injective ((linear K n alt).rep R) := by
  intro x y h
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (trivial_point x).trans (trivial_point y).symm
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have hx := (linear K n alt).realizes x
  rw [h] at hx
  exact Graph.point_ext (Hom.id (special K n alt))
    (toMatrix_injective (hx.unique_action ((linear K n alt).realizes y))) h

/-- A nontrivial scalar in the graph must occur on some test algebra. Otherwise
the generic matrix would descend, contrary to the explicit dual-number obstruction. -/
theorem detected (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (hn : 0 < n)
    (he : alt = true → 2 ≤ n) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (r : T), r^2 = 1 ∧ r ≠ 1 ∧
      ∃ x : (group K n alt).Point T, (π K n alt).point x = 1 ∧
        (linear K n alt).rep T x = r • (1 : Mat n T) := by
  by_contra h
  obtain ⟨y,hy⟩ := special_obstruction hn (reductive K hn he).smooth (full K n alt)
  apply (linear K n alt).descend (isogeny K hn he).1 _ y |>.elim
  · exact hy
  intro T _ _ x hx
  obtain ⟨r,hr,hx'⟩ := Axis.scalar (linear K n alt) x hx
  by_cases e : r = 1
  · rw [hx',e,one_smul]
  exact (h ⟨T,_,_,r,hr,e,x,hx,hx'⟩).elim

#print axioms isogeny
#print axioms detected

end
end PhaseTwo.ManuscriptLate.SpinComparison.Direct
