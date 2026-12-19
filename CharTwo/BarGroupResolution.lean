import CharTwo.BarRational
import CharTwo.BarGroup
import CharTwo.BarComoduleRestriction

/-!
# The representation-theoretic meaning of the first-kernel comparison

For arbitrary finite type affine group schemes, bar cohomology is
computed by an injective resolution in rational representations of
the first Frobenius kernel. Pullback under a homomorphism is the
restriction of derived endomorphisms, characterized up to equivariant
chain homotopy.
-/

namespace CharTwo.AffineGroup
noncomputable section
open Bar.FiniteGroup Bar.Resolution
open scoped TensorProduct

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (G : AffineGroup K A)

attribute [local instance] finite_first finite_dist

/-- These are the terms and maps of the injective resolution used to
define the ring `G.FirstExt` as derived endomorphisms. -/
theorem first_injective_resolution :
    (∀ c, (trivial G.firstGroup).coact c = c ⊗ₜ[K] (1 : G.First)) ∧
    Function.Injective (start G.aug) ∧
    (trivial G.firstGroup).Intertwines (resolutionTerm G.firstGroup 0)
      ((start G.aug).restrictScalars K) ∧
    (∀ n, IsInjective G.firstGroup (resolutionTerm G.firstGroup n)) ∧
    (∀ n, (resolutionTerm G.firstGroup n).Intertwines (resolutionTerm G.firstGroup (n+1))
      ((differential G.aug n).restrictScalars K)) ∧
    LinearMap.range (start G.aug) = LinearMap.ker (differential G.aug 0) ∧
    ∀ n, LinearMap.range (differential G.aug n) = LinearMap.ker (differential G.aug (n+1)) :=
  representation_resolution G.firstGroup

namespace Hom
variable {G} {J : AffineGroup K B} (f : G.Hom J)

/-- The derived restriction in cohomology of first kernels. -/
def pullExt : J.FirstExt →ₐ[K] G.FirstExt := restrictExt f.first.dual f.first.dual_aug

theorem pullExt_barExt (x : J.H) :
    f.pullExt (J.barExt x) = G.barExt (f.pullH x) :=
  restrictExt_natural f.first.dual f.first.dual_aug x

theorem pullExt_degree {q : ℕ} {x : J.FirstExt} (h : x ∈ J.FirstExtq q) :
    f.pullExt x ∈ G.FirstExtq q :=
  restrictExt_degree f.first.dual f.first.dual_aug h

/-- Comparison of resolutions from restriction of representations. -/
abbrev pullResolution : I J.aug →ₗ[K] I G.aug := restrictI f.first.dual f.first.dual_aug

theorem pullResolution_intertwines :
    (pullRep f.first (total J.firstGroup)).Intertwines (total G.firstGroup) f.pullResolution :=
  pull_equivariant f.first

theorem pullResolution_differential (x : I J.aug) :
    f.pullResolution (δ J.aug x) = δ G.aug (f.pullResolution x) :=
  restrictI_differential f.first.dual f.first.dual_aug x

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem pullResolution_start (c : K) :
    f.pullResolution (start J.aug (c : Ground J.aug)).val =
      (start G.aug (c : Ground G.aug)).val :=
  restrictI_start f.first.dual f.first.dual_aug c

/-- Equality after the manuscript pullback is precisely commutation
of the two derived endomorphisms up to a homotopy of the restricted
rational representations. -/
theorem pullH_iff {x : J.H} {y : G.H} {T : chainMaps J.aug} {S : chainMaps G.aug}
    (hx : J.barExt x = homotopyClass J.aug T) (hy : G.barExt y = homotopyClass G.aug S) :
    f.pullH x = y ↔
      ∃ L : I J.aug →ₗ[K] I G.aug,
        (pullRep f.first (total J.firstGroup)).Intertwines (total G.firstGroup) L ∧
        ∀ z, δ G.aug (L z) + L (δ J.aug z) =
          f.pullResolution (T.val z) - S.val (f.pullResolution z) := by
  rw [← G.barExt.injective.eq_iff, ← pullExt_barExt, hx, hy]
  exact pull_ext_iff f.first T S

end Hom
end
end CharTwo.AffineGroup
