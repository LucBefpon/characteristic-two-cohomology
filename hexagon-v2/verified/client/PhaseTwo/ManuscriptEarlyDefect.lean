import PhaseTwo.ResidualRootChamber

/-!
# The toral subspace in Lemma 5.1

The image of the torus under the orbit differential lands in the Lie
algebra of the *reduced* residual group M. Differentiate the norm on
the torus to prove this inclusion, then use its integral matrix for
the rank. The quotient in the lemma uses this actual subspace.
-/

namespace PhaseTwo.Manuscript.Orbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open Matrix CharTwo.AstraSprint.Levi CharTwo.Lattice CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {M : AffineGroup K B} {ι : M.Hom G}
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}

variable [IsAlgClosed K]

private theorem norm_mem (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (e : FixedEmbedding F n hs ι) {t : G.Point K} (ht : t ∈ F.T.τ.range) :
    t * (n * t * n⁻¹) ∈ ι.point.range := by
  have hinv : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  have hz := conjugated_torus hn ht
  rw [hinv] at hz ⊢
  refine (e.image _).mpr ⟨torus_subcentral F.T hs (F.T.τ.range.mul_mem ht hz), ?_⟩
  have h2 : n * n = 1 := by rwa [← pow_two]
  have he : n⁻¹ * (n * t * n) * n = t := by rw [← mul_assoc,inv_mul_cancel_left,mul_assoc,h2,mul_one]
  rw [← conjugate_at,map_mul,conjugate_at,conjugate_at,he,hinv]
  generalize n * t * n = z at hz ⊢
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨b,rfl⟩ := hz
  rw [← map_mul,mul_comm,map_mul]

variable [CharP K 2]

/-- The image of (1-w) on the ambient toral tangent space. -/
def toralDefect (F : G.Flag) (n : G.Point K) : Submodule K G.lie :=
  ((LinearMap.id - localAd n).comp (toralAxes F)).range

/-- The same subspace in Lie M, via the given closed embedding. -/
def defect (F : G.Flag) (n : G.Point K) (ι : M.Hom G) : Submodule K M.lie :=
  (toralDefect F n).comap ι.tangent

theorem defect_le (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (e : FixedEmbedding F n hs ι) : toralDefect F n ≤ ι.tangent.range := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.comp_apply, toralAxes, Fintype.linearCombination_apply, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  apply Submodule.smul_mem
  apply tangent_lift e.closed
  let y := Pi.basisFun ℤ (Fin F.rank) i
  let v := F.T.cocharacterTangent y
  have h := (F.T.cocharacter_velocity y).choose_spec
  have h' := h.mul (h.conj n)
  change v - localAd n v ∈ _
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (twice K (localAd n v))]
  intro z hz
  have ho := hz 1 (ι.point (R := K)).range.one_mem
  rw [Point.one_eval,Algebra.algebraMap_self_apply] at ho
  have hh := h' z
  unfold Symbol.RationalPath.First at hh
  exact hh.vanish fun t => sub_eq_zero.mpr ((hz _ (norm_mem hn hi e ⟨_,rfl⟩)).trans ho.symm)

variable [Algebra.FiniteType K A]

theorem defect_size (rank : d.RootRank) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (e : FixedEmbedding F n hs ι) : Module.finrank K (defect F n ι) = a_w w := by
  have hm : (defect F n ι).map ι.tangent = toralDefect F n := by
    rw [defect, Submodule.map_comap_eq, inf_eq_right.mpr (defect_le hn hi e)]
  rw [(Submodule.equivMapOfInjective ι.tangent (ι.inj_tangent e.closed)
    (defect F n ι)).finrank_eq, hm]
  let L := ((diffMatrix w)ᵀ.map (Int.castRingHom K)).mulVecLin
  have he : (LinearMap.id - localAd n).comp (toralAxes F) = (toralAxes F).comp L :=
    LinearMap.ext (group_diff_toralAxes rank hn hi)
  rw [toralDefect, he, LinearMap.range_comp, ← (Submodule.equivMapOfInjective (toralAxes F)
    (toralAxes_injective F) L.range).finrank_eq]
  change (((diffMatrix w).map (Int.castRingHom K))ᵀ).rank = _
  rw [Matrix.rank_transpose]
  exact diffOnField_rank w K

end
end PhaseTwo.Manuscript.Orbit
