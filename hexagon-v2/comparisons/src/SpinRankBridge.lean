import SpinOrdinaryCone
import SpinVectorCover
import SpinSmallCover
import PhaseTwo.ResidualReductive

/-!
# Scheme-level Corollary 12.4 on exactly the five families

Exhibit the ambient identity component as a reductive group. Identify
the ordinary reduced rank quotient and pull back its ideal along the
actual differential map of restricted cones.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅ cover₃ cover₄ cover₅)
open CharTwo.DegreeTable CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] tensor_finiteType Sp.finite special_finite
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {F : G.Flag} {d : F.Data}
    {n r : ℕ} {alt : Bool} [CharP K 2]

theorem KernelControl.point_injective {π : G.Hom H} (hk : KernelControl π) :
    Function.Injective (π.point (R := K)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨u,hu,he⟩ := hk.thin x hx
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply frobenius_inj K 2
  apply reduce_square (K := K) hu
  exact congrArg (fun g => Point.eval g a) (he.trans (map_one (Point.extend (G := G) (atOne K u))).symm)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

structure SplitCover (red : G.Reductive) (V : Small.Family G n alt)
    : Prop extends Comparison red V where
  full : Full K n alt
  reductive : (special K n alt).Reductive

theorem splitCover (red : G.Reductive) (V : Small.Family G n alt)
    (hk : KernelControl (ambientMap red V))
    (hd : Module.finrank K (ambient K n alt).lie ≤ Module.finrank K G.lie) :
    SplitCover red V := by
  let := red.domain
  have h := comparison red V hk hd
  let := Function.Injective.isDomain _ h.cover.pull_injective
  refine ⟨h,full_of_dimension red.smooth hk hd,Residual.reductive ?_⟩
  apply Residual.no_unipotent_of_bijective (Residual.no_unipotent red) (projection red V).point
  refine ⟨fun _ _ he => hk.point_injective ?_,h.cover.point_surjective⟩
  exact congrArg (inclusion K n alt).point he

theorem split_vector (M : Orthogonal.Vector d n alt) : SplitCover M.red M.family :=
  splitCover _ _ (vector_control M) (vector_bound M)

theorem split_three (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    SplitCover (Sp.reductive K 1) (cover₃ K) :=
  splitCover _ _ (control_three K) (odd_bound K 1)

theorem split_four (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    SplitCover (redFour K) (cover₄ K) :=
  splitCover _ _ (control_four K) (four_bound K)

theorem split_five (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    SplitCover (Sp.reductive K 2) (cover₅ K) :=
  splitCover _ _ (control_five K) (odd_bound K 2)

/-- The actual inverse-image ideal. There is no radical on the right. -/
abbrev inverseImage (red : G.Reductive) (V : Small.Family G n alt) (r : ℕ) :=
  Ideal.map (projection red V).pullN (rankIdeal K n r alt)

structure RankBridge (red : G.Reductive) (V : Small.Family G n alt) (r : ℕ) : Prop where
  split : SplitCover red V
  ordinary : Nonempty (SO.Ordinary K n r alt ≃ₐ[K] ((special K n alt).Cone ⧸ rankIdeal K n r alt))
  upstairs : Small.Result red (inverseImage red V r)

theorem vector_rank (M : Orthogonal.Vector d n alt) (hr : 1 ≤ r) (hu : r ≤ n)
    (he : alt = true → Even r) : RankBridge M.red M.family r := by
  have h := split_vector M
  refine ⟨h,h.full.rank_quotient hu,?_⟩
  rw [inverseImage,preimage_eq]
  exact Small.preimage_vector M hr hu he

theorem rank_B (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (hn : 3 ≤ n) (ht : HasType d (typeB n)) (hr : 1 ≤ r) (hu : r ≤ n) :
    ∃ M : Orthogonal.Vector d n false, RankBridge hs.reductive M.family r := by
  obtain ⟨M⟩ := Orthogonal.vectors_B hs hc hn ht
  exact ⟨M,vector_rank M hr hu (fun h => by cases h)⟩

theorem rank_D (hs : DerivedCover.Semisimple G) (hc : DerivedCover.SimplyConnected G)
    (hn : 3 ≤ n) (ht : HasType d (typeD n hn)) (hr : 1 ≤ r) (hu : r ≤ n) (he : Even r) :
    ∃ M : Orthogonal.Vector d n true, RankBridge hs.reductive M.family r := by
  obtain ⟨M⟩ := Orthogonal.vectors_D hs hc hn ht
  exact ⟨M,vector_rank M hr hu (fun _ => he)⟩

variable (K)
theorem rank_three : RankBridge (Sp.reductive K 1) (cover₃ K) 1 := by
  have h := split_three K
  refine ⟨h,h.full.rank_quotient le_rfl,?_⟩
  rw [inverseImage,preimage_eq]
  exact Small.preimage_three K

theorem rank_four : RankBridge (redFour K) (cover₄ K) 2 := by
  have h := split_four K
  refine ⟨h,h.full.rank_quotient le_rfl,?_⟩
  rw [inverseImage,preimage_eq]
  exact Small.preimage_four K

theorem rank_five (hr : 1 ≤ r) (hu : r ≤ 2) : RankBridge (Sp.reductive K 2) (cover₅ K) r := by
  have h := split_five K
  refine ⟨h,h.full.rank_quotient hu,?_⟩
  rw [inverseImage,preimage_eq]
  exact Small.preimage_five K hr hu

#print axioms vector_rank
#print axioms rank_B
#print axioms rank_D
#print axioms rank_three
#print axioms rank_four
#print axioms rank_five
end
end PhaseTwo.ManuscriptLate.SpinComparison
