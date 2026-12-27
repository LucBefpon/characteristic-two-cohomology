import AstraSprint.ZeroCubic
import AstraSprint.ZeroRoots

/-!
# Low-degree restriction via root triangles

Every even scalar function satisfying the root triangle equations gives a
weight-zero two-cycle. Extending these functions gives surjectivity without
a filtration hypothesis. In simply laced systems the equations reduce to
additivity on the root lattice, regardless of isogeny type.
-/
namespace CharTwo.AstraSprint.Parabolic
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Extension2C.ParabolicNonzeroWeights
open CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {S : Finset F.P}

open CharTwo.AstraSprint.ZeroRoots

theorem levi_neg (d : F.Data) (J : Finset F.P) : SymmetricRoots (leviRoots d J) := by
  intro a ha
  rw [mem_leviRoots, neg_neg]
  exact ((mem_leviRoots d).mp ha).symm

variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A]

/-- A finite system of scalar extension problems, with actual bracket coefficients. -/
def TriangleExtension (p : d.RootGroups) (h : p.RootSpaces) (S : Finset F.P) :=
  ∀ v : F.P → K, EvenOn S v → Triangle p h S v →
    ∃ k : F.P → K, EvenOn d.signedRoots k ∧ Triangle p h d.signedRoots k ∧
      ∀ a ∈ S, k a = v a

theorem weight_zero_of_extension (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) (hS : IsClosedRootSet d S)
    (hn : SymmetricRoots S) (hext : TriangleExtension p h S) :
    ∀ y ∈ Hqw p h ht hS 2 0, ∃ x ∈ Hqw p h ht (signedRoots_isClosedRootSet d) 2 0,
      resH p h ht hS (signedRoots_isClosedRootSet d) hS.subset x = y := by
  intro y hy
  obtain ⟨v, hv, hvcyc, rfl⟩ := normal_form p h ht hS hn hy
  obtain ⟨k, hk, htri, hagree⟩ := hext v hv ((cycle_iff_triangle p h ht hd hS hn hv).mp hvcyc)
  let Φ := signedRoots_isClosedRootSet d
  have hc := (cycle_iff_triangle p h ht hd Φ (fun _ ha => d.signed_neg ha) hk).mpr htri
  let z : (subD p h ht Φ).cycles := ⟨oppositeQ d.signedRoots k, hc⟩
  refine ⟨(subD p h ht Φ).cls z, (subD p h ht Φ).mem_piece.mpr
    ⟨z, oppositeQ_mem d.signedRoots k, rfl⟩, ?_⟩
  change (subD p h ht hS).cls ⟨resQ F hS.subset z.val, _⟩ = _
  exact congrArg (subD p h ht hS).cls (Subtype.ext (oppositeQ_restrict hS hk hv hagree))

/-- In a simply laced system the scalar equations are precisely root additivity. -/
theorem triangle_iff_additive (p : d.RootGroups) (h : p.RootSpaces) (sl : SimplyLaced d)
    (hS : IsClosedRootSet d S) (hn : SymmetricRoots S) {v : F.P → K} (hv : EvenOn S v) :
    Triangle p h S v ↔ RootAdditive S v := by
  constructor
  · intro ht
    refine ⟨hv, ?_⟩
    intro a b ha hb hab
    have hc := hn hab
    have hsum := add_neg_cancel (a+b)
    obtain ⟨hne, h₁, h₂⟩ := bracket_triple p h sl
      (hS.subset ha) (hS.subset hb) (hS.subset hc) hsum
    have hh := ht ha hb hc hsum
    rw [hv hab, ← h₂, ← h₁, ← add_mul, ← add_mul] at hh
    have hh' := (mul_eq_zero.mp hh).resolve_right hne
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hh'
  · intro hv' a b c ha hb hc hsum
    obtain ⟨_, h₁, h₂⟩ := bracket_triple p h sl
      (hS.subset ha) (hS.subset hb) (hS.subset hc) hsum
    have he : a + b = -c := eq_neg_of_add_eq_zero_left hsum
    have hh := hv'.2 ha hb (show a + b ∈ S by rw [he]; exact hn hc)
    rw [he, hv hc] at hh
    rw [← h₂, ← h₁, ← add_mul, ← hh, twice K]

/-- All standard Levi subsystems of simply laced groups admit extension,
including inseparable central quotients. -/
theorem simply_laced_extension (p : d.RootGroups) (h : p.RootSpaces) (hd : d.NoDouble)
    (sl : SimplyLaced d) {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    TriangleExtension p h (leviRoots d J) := by
  intro v hv htri
  have hL := leviRoots_isClosedRootSet h.support hd hJ
  obtain ⟨k, hk, heq⟩ := extend_levi h.support hJ
    ((triangle_iff_additive p h sl hL (levi_neg d J) hv).mp htri)
  exact ⟨k, hk.1, (triangle_iff_additive p h sl (signedRoots_isClosedRootSet d)
    (fun _ ha => d.signed_neg ha) hk.1).mpr hk, heq⟩

section Low

variable [IsAlgClosed K]

theorem parabolic_of_extension (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (he : TriangleExtension p h (leviRoots d J)) :
    let Φ := signedRoots_isClosedRootSet d
    let P := parabolicRoots_isClosedRootSet h.support hd hJ
    ∀ q ≤ 2, ∀ y ∈ (subD p h ht P).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht Φ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht P Φ P.subset x = y := by
  intro Φ P q hq
  rcases (show q ≤ 1 ∨ q = 2 by omega) with hq' | rfl
  · exact (parabolic_restriction_surjective_low_degrees red p h ht hd hJ).1 q hq'
  · apply (parabolic_restriction_surjective_low_degrees red p h ht hd hJ).2.2.1.mpr
    exact weight_zero_of_extension p h ht hd (leviRoots_isClosedRootSet h.support hd hJ)
      (levi_neg d J) he

theorem firstExt_of_extension {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} (ι : P.Hom G)
    (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (hinj : Function.Injective ι.tangent)
    (hrange : LinearMap.range ι.tangent = subLie p (parabolicRoots_isClosedRootSet h.support hd hJ).subset)
    (he : TriangleExtension p h (leviRoots d J)) :
    ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι.pullExt x = y := by
  obtain ⟨eP, hg, hp, hs⟩ := subgroup_pullExt_bridge ι p h ht
    (parabolicRoots_isClosedRootSet h.support hd hJ) hinj hrange
  intro q hq y hy
  obtain ⟨z, hz, hzy⟩ := parabolic_of_extension red p h ht hd hJ he q hq _ ((hp q y).mp hy)
  let x := (fullModelEquivH p h ht).symm z
  refine ⟨x, (hg q x).mpr (by simpa [x] using hz), eP.injective ?_⟩
  rw [hs, show fullModelEquivH p h ht x = z from (fullModelEquivH p h ht).apply_symm_apply z, hzy]

/-- Hexagon v1, Proposition 11.8, surjectivity in every degree at most two
for simply laced root data. No Levi group or filtration hypothesis occurs. -/
theorem simply_laced_parabolic (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) (sl : SimplyLaced d)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots) :
    let Φ := signedRoots_isClosedRootSet d
    let P := parabolicRoots_isClosedRootSet h.support hd hJ
    ∀ q ≤ 2, ∀ y ∈ (subD p h ht P).piece (homogeneousSubmodule (SubIndex F (parabolicRoots d J)) K q),
      ∃ x ∈ (subD p h ht Φ).piece (homogeneousSubmodule (SubIndex F d.signedRoots) K q),
        resH p h ht P Φ P.subset x = y :=
  parabolic_of_extension red p h ht hd hJ (simply_laced_extension p h hd sl hJ)

theorem simply_laced_firstExt {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} (ι : P.Hom G)
    (red : G.Reductive) (p : d.RootGroups) (h : p.RootSpaces)
    (ht : F.T.SelfCentralizing) (hd : d.NoDouble) (sl : SimplyLaced d)
    {J : Finset F.P} (hJ : J ⊆ simpleRoots d.roots)
    (hinj : Function.Injective ι.tangent)
    (hrange : LinearMap.range ι.tangent = subLie p (parabolicRoots_isClosedRootSet h.support hd hJ).subset) :
    ∀ q ≤ 2, ∀ y ∈ P.FirstExtq q, ∃ x ∈ G.FirstExtq q, ι.pullExt x = y :=
  firstExt_of_extension ι red p h ht hd hJ hinj hrange (simply_laced_extension p h hd sl hJ)

end Low

end
end CharTwo.AstraSprint.Parabolic

