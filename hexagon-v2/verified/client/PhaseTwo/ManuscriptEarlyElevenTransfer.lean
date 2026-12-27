import PhaseTwo.ManuscriptEarlyElevenSelector
import PhaseTwo.ManuscriptEarlyElevenDecompose

/-! # Transporting the even-weight cohomology description to derived Ext -/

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

variable {S : Finset F.P}

theorem transfer (red : G.Reductive) (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (hd : d.NoDouble) (hS : IsClosedRootSet d S) (hpos : d.roots ⊆ S)
    (hb : F.minus ≤ (ι.point (R := K)).range)
    (lift : ∀ y ∈ P.FirstExtq 2, ∃ x ∈ G.FirstExtq 2, ι.pullExt x = y)
    (e : P.FirstExt ≃ₐ[K] (subD p hp ht hS).H)
    (hG : ∀ x, x ∈ G.FirstExtq 2 ↔ fullModelEquivH p hp ht x ∈
      (subD p hp ht (signedRoots_isClosedRootSet d)).piece
        (homogeneousSubmodule (SubIndex F d.signedRoots) K 2))
    (hP : ∀ y, y ∈ P.FirstExtq 2 ↔ e y ∈ (subD p hp ht hS).piece
        (homogeneousSubmodule (SubIndex F S) K 2))
    (he : ∀ x : G.FirstExt, e (ι.pullExt x) =
      resH p hp ht hS (signedRoots_isClosedRootSet d) hS.subset (fullModelEquivH p hp ht x))
    (ha : a ≠ 0) (y : P.FirstExt) :
    y ∈ ExtSpace ι F 2 a ↔ e y ∈ Hqw p hp ht hS 2 a := by
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := lift y hy.1
    obtain ⟨s,u,hu,hs⟩ := decompose hp ht ((hG x).mp hx)
    have hey : y = ∑ b ∈ s, ι.pullExt (u b) := by rw [← map_sum,← hs,hxy]
    rw [select hb s (fun b => ι.pullExt (u b)) (fun b => pull_weight ι hp ht (hu b)) hy.2 hey]
    split
    · rw [he]
      exact resH_maps_Hqw p hp ht hS _ _ 2 a (hu a)
    · rw [map_zero]; exact Submodule.zero_mem _
  · intro hy
    refine ⟨(hP y).mpr (Hqw_le_degree p hp ht hS 2 a hy),?_⟩
    obtain ⟨z,hz,hzy⟩ := resH_surj_degree_two_nonzero_weight red p hp ht hd hS hpos ha _ hy
    obtain ⟨x,rfl⟩ := (fullModelEquivH p hp ht).surjective z
    have hxy : ι.pullExt x = y := e.injective ((he x).trans hzy)
    rw [← hxy]
    exact pull_weight ι hp ht hz

end
end PhaseTwo.Manuscript.Parabolic
