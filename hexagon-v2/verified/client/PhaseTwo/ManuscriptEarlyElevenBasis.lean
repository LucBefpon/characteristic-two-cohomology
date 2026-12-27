import PhaseTwo.ManuscriptEarlyElevenFormula

/-! # The geometric basis theorem for Chevalley coordinates -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension2C.ParabolicNonzeroWeights CharTwo.Extension2C.ParabolicWeylLift
open MvPolynomial

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {P : AffineGroup K B} {ι : P.Hom G}

open CharTwo.Extension.WeylInvolutions
variable {S : Finset F.P}

/-- The algebra isomorphism in these coordinates is graded and compatible with
restriction. It also identifies the actual nonzero weight spaces in degree two. -/
def BasisDescription (ι : P.Hom G) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) : Prop :=
  ∃ (S : Finset F.P) (hS : IsClosedRootSet d S)
    (e : P.FirstExt ≃ₐ[K] (subD p hp ht hS).H),
    d.roots ⊆ S ∧
    (∀ a, ∀ ha : a ∈ d.signedRoots, a ∈ S ↔ rootVec p a ha ∈ ι.tangent.range) ∧
    (∀ q y, y ∈ P.FirstExtq q ↔ e y ∈ (subD p hp ht hS).piece
      (homogeneousSubmodule (SubIndex F S) K q)) ∧
    (∀ x : G.FirstExt, e (ι.pullExt x) =
      resH p hp ht hS (signedRoots_isClosedRootSet d) hS.subset (fullModelEquivH p hp ht x)) ∧
    (∀ a, a ≠ 0 → ∀ y, y ∈ ExtSpace ι F 2 a ↔ e y ∈ Hqw p hp ht hS 2 a) ∧
    (∀ a, 2 • a ≠ 0 → Formula ι hp ht hS e a)

theorem geometric_basis (red : G.Reductive) (hi : ι.ClosedImmersion)
    (sm : P.Smooth) (hb : F.minus ≤ (ι.point (R := K)).range)
    (hp : p.RootSpaces) (ht : F.T.SelfCentralizing) (hd : d.NoDouble)
    (hc : ChevalleyNormalized p hp) :
    BasisDescription ι hp ht := by
  let J := simpleSet d (ι.point (R := K)).range
  let hS := parabolicRoots_isClosedRootSet hp.support hd
    (simple_subset d (ι.point (R := K)).range)
  have hpos := roots_subset_parabolicRoots d J
  obtain ⟨e,hG,hP,he⟩ := subgroup_pullExt_bridge ι p hp ht hS
    (ι.inj_tangent hi) (smooth_range hp ht hd hi sm hb)
  have hu := proposition11_8_restriction d red hi sm hb 2 le_rfl
  have hw (a : F.P) (ha : a ≠ 0) := transfer red hp ht hd hS hpos hb hu e (hG 2) (hP 2) he ha
  exact ⟨_,hS,e,hpos,fun _ ha => smooth_roots hp hd hi sm hb ha,hP,he,hw,
    fun _ ha => formula_of_weight red hp ht hd hS hpos hc e ha (hw _ ha)⟩

end
end PhaseTwo.Manuscript.Parabolic
