import PhaseTwo.ManuscriptEarlyElevenEigen

/-! # Torus decomposition of homogeneous derived classes -/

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

theorem decompose (hp : p.RootSpaces) (ht : F.T.SelfCentralizing)
    {q : ℕ} {x : G.FirstExt}
    (hx : fullModelEquivH p hp ht x ∈ (subD p hp ht (signedRoots_isClosedRootSet d)).piece
      (homogeneousSubmodule (SubIndex F d.signedRoots) K q)) :
    ∃ (s : Finset F.P) (u : F.P → G.FirstExt),
      (∀ b, fullModelEquivH p hp ht (u b) ∈ Hqw p hp ht (signedRoots_isClosedRootSet d) q b) ∧
      x = ∑ b ∈ s, u b := by
  let hΦ := signedRoots_isClosedRootSet d
  let D := subD p hp ht hΦ
  obtain ⟨z,hz,he⟩ := D.mem_piece.mp hx
  let zμ (b : F.P) : D.cycles :=
    ⟨weightProjQ F d.signedRoots b z.val, by
      change (subD p hp ht hΦ).d (weightProjQ F d.signedRoots b z.val) = 0
      rw [weightProjQ_d,D.d_cycle z,map_zero]⟩
  refine ⟨z.val.support.image (monomialWeight d.signedRoots),
    fun b => (fullModelEquivH p hp ht).symm (D.cls (zμ b)),fun b => ?_,?_⟩
  · rw [AlgEquiv.apply_symm_apply]
    exact D.mem_piece.mpr ⟨zμ b,⟨weightProjQ_homogeneous d.signedRoots b hz,
      weightProjQ_mem d.signedRoots b z.val⟩,rfl⟩
  · apply (fullModelEquivH p hp ht).injective
    rw [← he,← map_sum,AlgEquiv.apply_symm_apply,← map_sum]
    apply congrArg D.cls
    apply Subtype.ext
    change z.val = D.cycles.val (∑ b ∈ z.val.support.image (monomialWeight d.signedRoots), zμ b)
    rw [map_sum]
    exact (sum_weightProjQ d.signedRoots z.val).symm

end
end PhaseTwo.Manuscript.Parabolic
