import PhaseTwo.ManuscriptOrbitSmoothRoots

/-!
# Linear root coordinates and opposite brackets

Use one coordinate for each signed root, independently of the
normalization of the two rank-one parameters. The coroot formula
uses the specified parameters and records the resulting scalar.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


structure Axes (d : F.Data) where
  rank : d.RootRank
  roots : d.RootGroups
  spaces : roots.RootSpaces

theorem axes (red : G.Reductive) (d : F.Data) : Nonempty (Axes d) := by
  let := red.domain
  obtain ⟨r,h⟩ := root_structure K G red F d
  exact ⟨r,r.rootGroups h,r.spaces h⟩

namespace Axes
variable (P : Axes d)

def coor (i : d.signedRoots) : G.lie →ₗ[K] K :=
  let e := LinearEquiv.ofBijective d.rootEmbedding ⟨d.rootEmbedding_injective,P.rank.onto⟩
  (LinearMap.proj i).comp ((LinearMap.snd K _ _).comp e.symm.toLinearMap)

theorem coor_at (i : d.signedRoots) (x : d.RootCoordinates) :
    P.coor i (d.rootEmbedding x) = x.2 i := by
  let e := LinearEquiv.ofBijective d.rootEmbedding ⟨d.rootEmbedding_injective,P.rank.onto⟩
  change (e.symm (e x)).2 i = _
  rw [e.symm_apply_apply]

theorem projected (i : d.signedRoots) (x : G.lie) :
    d.weightProj i.val x = P.coor i x • d.signedVector i := by
  obtain ⟨y,rfl⟩ := P.rank.onto x
  rw [d.rootEmbedding_root,P.coor_at]

theorem coor_self (i : d.signedRoots) : P.coor i (d.signedVector i) = 1 := by
  apply smul_left_injective K (d.signedVector_ne i)
  dsimp only
  rw [← P.projected,d.weightProj_same (d.signedVector_weight i),one_smul]

theorem coor_other (i : d.signedRoots) {c : F.P} {v : G.lie}
    (hw : F.T.Weight c v) (hi : i.val ≠ c) : P.coor i v = 0 := by
  apply smul_left_injective K (d.signedVector_ne i)
  dsimp only
  rw [← P.projected,d.weightProj_other hi hw,zero_smul]

theorem coor_ne (i : d.signedRoots) {v : G.lie}
    (hw : F.T.Weight i.val v) (hv : v ≠ 0) : P.coor i v ≠ 0 := by
  intro h
  apply hv
  rw [← d.weightProj_same hw,P.projected,h,zero_smul]

theorem expand (x : G.lie) :
    x = d.weightProj 0 x + ∑ i, P.coor i x • d.signedVector i := by
  obtain ⟨y,rfl⟩ := P.rank.onto x
  simp only [d.rootEmbedding_zero,P.coor_at]
  rfl

include P in
theorem toral (x : G.lie) : d.weightProj 0 x ∈ subgroupLie F.T.τ.range :=
  P.rank.central _ (d.weightProj_weight _ _)

include P in
theorem zero_square (i : d.signedRoots) : G.rsq (d.signedVector i) = 0 :=
  P.spaces.signed_square i.property (d.signedVector_weight i)

include P in
theorem opposite {a : F.P} (ha : a ∈ d.roots) {x y : G.lie}
    (hx : F.T.Weight a x) (hy : F.T.Weight (-a) y) :
    ∃ c : K, G.model.ad x y = c • (P.roots.root a ha).corootTangent := by
  obtain ⟨u,rfl⟩ := P.spaces.plus _ ha _ hx
  obtain ⟨v,rfl⟩ := P.spaces.minus _ ha _ hy
  exact ⟨v*u,by rw [map_smul,G.model.ad_symm,map_smul,smul_smul,Root.coroot_bracket _ ha]⟩

theorem brackets (h : Orthogonal d) (i j : d.signedRoots) :
    G.model.ad (d.signedVector i) (d.signedVector j) = 0 ∨
    ∃ (a : F.P) (ha : a ∈ d.roots) (c : K),
      G.model.ad (d.signedVector i) (d.signedVector j) =
        c • (P.roots.root a ha).corootTangent := by
  by_cases he : i.val + j.val = 0
  · right
    rcases (d.mem_signedRoots _).mp i.property with hi | hi
    · have hj := d.signedVector_weight j
      rw [eq_neg_of_add_eq_zero_right he] at hj
      exact ⟨_,hi,P.opposite hi (d.signedVector_weight i) hj⟩
    have hj := d.signedVector_weight j
    rw [eq_neg_of_add_eq_zero_right he] at hj
    rw [G.model.ad_symm]
    exact ⟨_,hi,P.opposite hi hj (by rw [neg_neg]; exact d.signedVector_weight i)⟩
  left
  by_contra hn
  exact h.no_sum i.property j.property ((d.mem_signedRoots _).mpr (P.rank.support _ he _ hn
    ((d.signedVector_weight i).ad (d.signedVector_weight j))))

end Axes

end PhaseTwo.ManuscriptOrbit.Smooth
