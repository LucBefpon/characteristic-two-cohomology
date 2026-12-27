import PhaseTwo.ManuscriptMinusculeTriples

/-!
# Identification of the signed E₇ triples with the actual coordinate polynomials
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.DegreeTable
variable {ht : HasType d typeE7} (hp : Pinned p) (sc : SimplyConnected ht)

open MvPolynomial

/-- Signed root labels index the root vectors. Our coordinates carry the opposite weight. -/
def labels (hp : Pinned p) (ht : HasType d typeE7) :
    SignedRoot typeE7 ≃ ↥d.signedRoots := by
  have hs (b : SignedRoot typeE7) : -ht.rootMap (signedVec typeE7 b) ∈ d.signedRoots := by
    rcases b with ⟨_ | _,i⟩
    · rw [signedVec_neg,map_neg,neg_neg]
      exact positive_signed (roots hp.red ht i).property
    rw [signedVec_pos]
    exact negative_signed (roots hp.red ht i).property
  refine Equiv.ofBijective (fun b => ⟨_,hs b⟩) ⟨fun i j he => ?_,fun i => ?_⟩
  · exact signedVec_injective _ (ht.rootMap_injective (neg_injective (congrArg Subtype.val he)))
  rcases (d.mem_signedRoots _).mp i.property with h|h
  · obtain ⟨v,hv,he⟩ := (ht.mem_roots_iff hp.red _).mp h
    exact ⟨(false,⟨v,hv⟩),Subtype.ext (by change -ht.rootMap (-v) = _;rw [map_neg,neg_neg];exact he)⟩
  obtain ⟨v,hv,he⟩ := (ht.mem_roots_iff hp.red _).mp h
  exact ⟨(true,⟨v,hv⟩),Subtype.ext ((congrArg Neg.neg he).trans (neg_neg _))⟩

/-- Evaluation on polynomials in root variables only. -/
def signedEval (hp : Pinned p) (ht : HasType d typeE7) :
    MvPolynomial (ChevIdx typeE7) K →ₐ[K] G.Q :=
  aeval (Sum.elim (fun _ => 0) (fun i => signedC hp (labels hp ht i)))

include hp
theorem label_neg (i : ↥typeE7.posRoots) :
    labels hp ht (false,i) = pos (roots hp.red ht i) := by
  apply Subtype.ext
  change -ht.rootMap (signedVec _ _) = ht.rootMap i.val
  rw [signedVec_neg,map_neg,neg_neg]

theorem mem_labels {x : Fin 7 → ℤ} (he : -ht.rootMap x = (2 : ℤ) • lam)
    (s : Finset (SignedRoot typeE7)) :
    s ∈ signedTriplesE7 x ↔ (labels hp ht).finsetCongr s ∈ triples d lam := by
  rw [signedTriplesE7,Finset.mem_filter,Finset.mem_powersetCard,
    and_iff_right (Finset.subset_univ _),mem_triples,Equiv.finsetCongr_apply,Finset.card_map,
    Finset.sum_map,← he]
  have h : ∑ i ∈ s, ((labels hp ht).toEmbedding i).val =
      -ht.rootMap (∑ i ∈ s, signedVec typeE7 i) := by rw [map_sum,← Finset.sum_neg_distrib];rfl
  rw [h,neg_inj,ht.rootMap_injective.eq_iff]

theorem eval_labels {x : Fin 7 → ℤ} (he : -ht.rootMap x = (2 : ℤ) • lam) :
    signedEval hp ht (signedPartPoly typeE7 K (signedTriplesE7 x)) = tripleSum hp lam := by
  rw [signedPartPoly,map_sum,tripleSum]
  apply Finset.sum_equiv (labels hp ht).finsetCongr (mem_labels hp he)
  intro s _
  rw [map_prod,Equiv.finsetCongr_apply,Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => aeval_X _ _

end
end PhaseTwo.ManuscriptMinuscule
