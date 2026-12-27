import SpinImageComponent
import PhaseTwo.ManuscriptLateOrthogonalRank

/-!
# Actual morphisms for the release's vector families

The action on the generic group point determines a homomorphism into the
matrix scheme. Restrict it to the special group. Its evaluation at the
generic infinitesimal point gives exactly the release's pullback ideal.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation CharTwo.OrbitOpen
open SO (Index End)
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {n : ℕ} {alt : Bool}
    [CharP K 2]

theorem toMatrix_extend (u : R →ₐ[K] S) (x : (special K n alt).Point R) :
    toMatrix (Point.extend u x) = (toMatrix x).map u := rfl

/-- The domain-idempotent tests of SO.Special applied to arbitrary test algebras. -/
def SpecialTest (K : Type) [Field K] [Algebra K R] (g : End n alt R) : Prop :=
  SO.Orthogonal g ∧ ∀ p : Poly K n alt,
    (∀ (T : Type) [CommRing T] [Algebra K T] [IsDomain T] (h : End n alt T),
      SO.Orthogonal h → (evalMatrix h p)^2 = evalMatrix h p) →
      evalMatrix g p = evalMatrix (1 : End n alt R) p

theorem special_test (x : (special K n alt).Point R) : SpecialTest K (toMatrix x) := by
  let y := (inclusion K n alt).point x
  change SpecialTest K (matrix y)
  refine ⟨matrix_orthogonal y,fun p hp => ?_⟩
  rw [← map_one (matrix (K := K) (n := n) (alt := alt) (R := R)),← quotient_eval,← quotient_eval]
  exact domain_value x _ ((domains_iff _).mpr hp)

variable [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (V : Small.Family G n alt)

def universal (red : G.Reductive) (V : Small.Family G n alt) : Isom n alt A :=
  let := red.domain
  let := charP_of_injective_algebraMap (algebraMap K A).injective 2
  ⟨V.ρ A G.generic,V.orthogonal red G.generic⟩

def evaluate (red : G.Reductive) (V : Small.Family G n alt) (x : G.Point R) :
    (ambient K n alt).Point R := ⟨x.eval.comp (eval K (universal red V))⟩

omit [IsAlgClosed K] in
theorem evaluate_eq [CharP R 2] (x : G.Point R) :
    matrix (evaluate red V x) = V.ρ R x := by
  let := red.domain
  let := charP_of_injective_algebraMap (algebraMap K A).injective 2
  have he : (universal red V).val.map x.eval = V.ρ R x := V.natural G.generic x.eval
  rw [← he]
  ext i j
  exact congrArg x.eval (eval_entry K (universal red V) i j)

def ambientMap (red : G.Reductive) (V : Small.Family G n alt) : G.Hom (ambient K n alt) where
  pull := eval K (universal red V)
  product := by
    intro T _ _ x y
    change evaluate red V (x*y) = evaluate red V x * evaluate red V y
    apply matrix_injective
    rcases subsingleton_or_nontrivial T with h|h
    · exact Subsingleton.elim _ _
    let := charP_of_injective_algebraMap (algebraMap K T).injective 2
    rw [map_mul,evaluate_eq,evaluate_eq,evaluate_eq,map_mul]

def projection (red : G.Reductive) (V : Small.Family G n alt) : G.Hom (special K n alt) :=
  let := red.domain
  restrict (ambientMap red V)

omit [IsAlgClosed K] in
theorem ambientMap_eq [CharP R 2] (x : G.Point R) :
    matrix ((ambientMap red V).point x) = V.ρ R x := evaluate_eq red V x

theorem projection_eq [CharP R 2] (x : G.Point R) :
    toMatrix ((projection red V).point x) = V.ρ R x := evaluate_eq red V x

omit [IsAlgClosed K] in
theorem ambient_kernel [CharP R 2] (x : G.Point R) :
    (ambientMap red V).point x = 1 ↔ V.ρ R x = 1 := by
  rw [← matrix_injective.eq_iff,ambientMap_eq,map_one]

theorem projection_kernel [CharP R 2] (x : G.Point R) :
    (projection red V).point x = 1 ↔ V.ρ R x = 1 := by
  rw [← toMatrix_injective.eq_iff,projection_eq,map_one]

/-- The slope is taken after mapping into the represented special orthogonal group. -/
def projectedIdeal (π : G.Hom (special K n alt)) (r : ℕ) : Ideal G.Cone :=
  Small.preideal G r ((toMatrix (π.point (Small.generic G))).map (DualTest.slope K G.Cone))

theorem projectedIdeal_eq (r : ℕ) :
    projectedIdeal (projection red V) r = Small.preimageIdeal red V r := by
  let := Small.infinitesimal_char red
  rw [projectedIdeal,projection_eq]
  rfl

/-- The two properties used to pass from a vector representation to the actual
identity component. These will be proved separately for all five families. -/
structure Comparison (red : G.Reductive) (V : Small.Family G n alt) : Prop where
  cover : CentralIsogeny (projection red V)
  tests : ∀ {T : Type} [CommRing T] [Algebra K T] (g : End n alt T), SpecialTest K g →
    ∃ x : (special K n alt).Point T, toMatrix x = g

theorem comparison (hk : KernelControl (ambientMap red V))
    (hd : Module.finrank K (ambient K n alt).lie ≤ Module.finrank K G.lie) :
    Comparison red V := by
  let := red.domain
  let := finite K n alt
  refine ⟨component_isogeny red.smooth hk hd,?_⟩
  intro T _ _ g hg
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) g).mpr hg.1
  suffices y ∈ ((inclusion K n alt).point (R := T)).range by
    obtain ⟨x,rfl⟩ := this
    exact ⟨x,rfl⟩
  apply (component_on_tests red.smooth hk hd y).mpr
  intro b hb
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K (ideal K n alt)) b
  have hp := (domains_iff p).mp (by
    intro U _ _ _ z
    rw [← map_pow,hb])
  have he := hg.2 p hp
  rw [← map_one (matrix (K := K) (n := n) (alt := alt) (R := T)),
    ← quotient_eval,← quotient_eval] at he
  exact he

variable {red V}

theorem Comparison.fppf (h : Comparison red V) :
    Fppf (projection red V).pull.toRingHom :=
  let := special_finite K n alt
  Rep.isogeny_fppf h.cover

theorem Comparison.lift (h : Comparison red V) (g : End n alt R) (hg : SpecialTest K g) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : R →ₐ[K] T),
    Fppf u.toRingHom ∧ ∃ x : G.Point T, toMatrix ((projection red V).point x) = g.map u := by
  obtain ⟨y,rfl⟩ := h.tests g hg
  obtain ⟨T,_,_,u,v,hu,hc⟩ := Rep.fppf_square h.fppf y.eval
  refine ⟨T,_,_,u,hu,⟨v⟩,?_⟩
  rw [← toMatrix_extend]
  exact congrArg toMatrix (Point.ext hc.square.symm)

end
end PhaseTwo.ManuscriptLate.SpinComparison
