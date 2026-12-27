import RatPointMaps
import RatFirst

/-!
# A comparison starting entirely with the test-algebra definition

The input objects are natural actions on all scalar extensions. The
augmentation is from k with the trivial action, all other arrows are
equivariant after every scalar extension, and the extension property
for each term quantifies over natural actions. Cohomology uses the
fixed vectors of those actions with the actual differential.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

structure PointResolution (G : AffineGroup K A) where
  V : ℕ → Type
  [group : ∀ n, AddCommGroup (V n)]
  [scalar : ∀ n, Module K (V n)]
  action : ∀ n, PointRep G (V n)
  start : K →ₗ[K] V 0
  d : ∀ n, V n →ₗ[K] V (n+1)
  fixed_start : ∀ c, (action 0).IsFixed (start c)
  commute : ∀ n, (action n).Equivariant (action (n+1)) (d n)
  mono : Function.Injective start
  exact₀ : LinearMap.range start = LinearMap.ker (d 0)
  exact : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n+1))
  injective : ∀ n, (action n).Injective

attribute [instance] PointResolution.group PointResolution.scalar

namespace PointResolution
variable (J : PointResolution G)

def inv : Cpx K where
  V n := (J.action n).invariants
  d n := ((J.d n).comp (J.action n).invariants.subtype).codRestrict _ fun x =>
    PointRep.map_fixed (J.commute n) x.property
  sq n x := Subtype.ext (show J.d (n+1) (J.d n x.val) = 0 from
    LinearMap.mem_ker.mp ((J.exact n) ▸ LinearMap.mem_range_self (J.d n) x.val))

variable [Module.Finite K A]

def terms : RationalTerms G where
  obj n := (J.action n).bundle
  start := J.start
  d := J.d
  start_rep c := by
    erw [trivial_coact, TensorProduct.map_tmul]
    exact ((J.action 0).fixed_iff _).mp (J.fixed_start c)
  d_rep n := (PointRep.equivariant_iff _ _ _).mp (J.commute n)
  mono := J.mono
  exact₀ := J.exact₀
  exact := J.exact
  injective n := (PointRep.injective_iff _).mp (J.injective n)

/-- Every released resolution can also be used in the test convention. -/
def ofTerms (I : RationalTerms G) : PointResolution G where
  V n := (I.obj n).space
  action n := PointRep.ofComodule (I.obj n).rep
  start := I.start
  d := I.d
  fixed_start c := by
    apply (PointRep.fixed_iff _ _).mpr
    change (PointRep.ofComodule (I.obj 0).rep).comodule.coact (I.start c) = _
    erw [PointRep.coaction_ofComodule, I.start_rep, trivial_coact, TensorProduct.map_tmul]
    rfl
  commute n := by
    rw [PointRep.equivariant_iff, PointRep.coaction_ofComodule, PointRep.coaction_ofComodule]
    exact I.d_rep n
  mono := I.mono
  exact₀ := I.exact₀
  exact := I.exact
  injective n := by
    rw [PointRep.injective_iff, PointRep.coaction_ofComodule]
    exact I.injective n

def forward : Cpx.Map J.inv (TermsFixed.inv J.terms) where
  f n := (J.action n).invariants.subtype.codRestrict _ fun x =>
    ((J.action n).fixed_iff x.val).mp x.property
  comm _ _ := rfl

def backward : Cpx.Map (TermsFixed.inv J.terms) J.inv where
  f n := (fixed (J.terms.obj n)).subtype.codRestrict _ fun x =>
    ((J.action n).fixed_iff x.val).mpr x.property
  comm _ _ := rfl

def cohomology (q : ℕ) : J.inv.H q ≃ₗ[K] (TermsFixed.inv J.terms).H q where
  toLinearMap := J.forward.onH q
  invFun := J.backward.onH q
  left_inv x := by
    obtain ⟨w, rfl⟩ := J.inv.onto q x
    exact congrArg (J.inv.cls q) (show J.backward.onZ q (J.forward.onZ q w) = w from rfl)
  right_inv x := by
    obtain ⟨w, rfl⟩ := (TermsFixed.inv J.terms).onto q x
    exact congrArg ((TermsFixed.inv J.terms).cls q)
      (show J.forward.onZ q (J.backward.onZ q w) = w from rfl)

theorem cohomology_cls {q : ℕ} (x : J.inv.Z q) :
    J.cohomology q (J.inv.cls q x) =
      (TermsFixed.inv J.terms).cls q (J.forward.onZ q x) := rfl

theorem onZ_val {q : ℕ} (x : J.inv.Z q) :
    (J.forward.onZ q x).val.val = x.val.val := rfl

end PointResolution

namespace First
variable [CharP K 2] [Algebra.FiniteType K A] (G : AffineGroup K A)
attribute [local instance] finite_first finite_dist
variable (J : PointResolution G.firstGroup)

def pointsComparison (q : ℕ) : J.inv.H q ≃ₗ[K] G.FirstExtq q :=
  (J.cohomology q).trans (toFirst G J.terms q)

theorem pointsComparison_cls {q : ℕ} (z : J.inv.Z q) :
    pointsComparison G J q (J.inv.cls q z) =
      toFirst G J.terms q ((TermsFixed.inv J.terms).cls q (J.forward.onZ q z)) := rfl

end First
end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.PointResolution.ofTerms
#print axioms CharTwo.RatCoh.PointResolution.cohomology
#print axioms CharTwo.RatCoh.First.pointsComparison
#print axioms CharTwo.RatCoh.First.pointsComparison_cls
