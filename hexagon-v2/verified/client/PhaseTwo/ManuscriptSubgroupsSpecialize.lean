import PhaseTwo.ManuscriptSubgroupsHalf

/-! # Corollary 10.3, specializing a simultaneous lift to an algebraically closed field -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

/-- If a point acquires a lift over a nonzero algebra, a finite-type
source allows a lift over the algebraically closed field itself. -/
theorem specialize_lift [IsAlgClosed L] [Algebra.FiniteType K B]
    (f : A →ₐ[K] B) (x : A →ₐ[K] L) {R : Type} [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra L R] [IsScalarTower K L R]
    (y : B →ₐ[K] R) (h : ∀ a, y (f a) = algebraMap L R (x a)) :
    ∃ z : B →ₐ[K] L, z.comp f = x := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := B)
  let S := Algebra.adjoin L (y '' (s : Set B))
  let : Algebra.FiniteType L S := Algebra.FiniteType.adjoin_of_finite (s.finite_toSet.image _)
  have hy (b) : y b ∈ S.restrictScalars K := by
    have hb : b ∈ Algebra.adjoin K (s : Set B) := by rw [hs];trivial
    induction hb using Algebra.adjoin_induction with
    | mem u hu => exact Algebra.subset_adjoin ⟨u,hu,rfl⟩
    | algebraMap c => rw [y.commutes]; exact (S.restrictScalars K).algebraMap_mem _
    | add u v _ _ hu hv => rw [map_add];exact S.add_mem hu hv
    | mul u v _ _ hu hv => rw [map_mul];exact S.mul_mem hu hv
  let v : B →ₐ[K] S := y.codRestrict (S.restrictScalars K) hy
  obtain ⟨I,hI⟩ := Ideal.exists_maximal S
  obtain ⟨z,_⟩ := Vertex.maximal_character L I
  refine ⟨(z.restrictScalars K).comp v,AlgHom.ext (fun a => ?_)⟩
  change z (v (f a)) = x a
  rw [show v (f a) = algebraMap L S (x a) from Subtype.ext (h a),z.commutes,
    Algebra.algebraMap_self_apply]

end
end PhaseTwo.ManuscriptSubgroups
