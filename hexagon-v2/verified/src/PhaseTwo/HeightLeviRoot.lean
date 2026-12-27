import LeviCheck.Position
import CharTwo.SymbolIndexCharts

/-! # Matching torus charts compare root and coroot pairings -/

namespace PhaseTwo.HeightLevi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

theorem transpose (e : F.P ≃ₗ[ℤ] P.P) (x : F.P) (y : F.Y) :
    Lattice.pair (e x) (dualMap e.symm.toLinearMap y) = Lattice.pair x y := by
  rw [dual_pair,LinearEquiv.coe_coe,e.symm_apply_apply]

/-- A normalizer representative for a Levi reflection also acts in the
ambient group on the full torus. -/
theorem push_coroot (h : Matches ι e) {a : F.P} {y : F.Y} (ha : F.Coroot a y) :
    P.Coroot (e a) (dualMap e.symm.toLinearMap y) := by
  obtain ⟨n,hn⟩ := ha.2
  refine ⟨(transpose e a y).trans ha.1,ι.point n,fun t => ?_⟩
  obtain ⟨u,rfl⟩ := Matches.onto e t
  rw [← h,← map_inv,← map_mul,← map_mul,hn,h,character_pull,LinearEquiv.coe_coe,
    e.symm_apply_apply,map_mul,map_inv,pull_cochar]

theorem pair_negative (x : F.P) (y : F.Y) :
    Lattice.pair x (-y) = -Lattice.pair x y := by
  simp only [Lattice.pair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem negate_coroot {a : F.P} {y : F.Y} (ha : F.Coroot a y) :
    F.Coroot (-a) (-y) := by
  obtain ⟨n,hn⟩ := ha.2
  refine ⟨by rw [neg_pair,pair_negative,neg_neg,ha.1],n,fun t => ?_⟩
  rw [hn,character_neg,cocharacter_neg_inv (F := F)]

/-- The positive root representing the image of a Levi root up to sign. -/
def imageRoot (d : P.Data) (e : F.P ≃ₗ[ℤ] P.P) (a : F.P) : P.P :=
  if e a ∈ d.roots then e a else -(e a)

theorem image_injective (d : F.Data) (u : P.Data) (hs : d.Signed) :
    Set.InjOn (imageRoot u e) d.roots := by
  intro a ha b hb hab
  have hn : a ≠ -b := by
    intro he
    exact hs.asymmetric hb (he ▸ ha)
  have hne : e a ≠ -e b := fun h => hn (e.injective (h.trans (map_neg e b).symm))
  unfold imageRoot at hab
  split at hab <;> split at hab
  · exact e.injective hab
  · exact (hne hab).elim
  · exact (hne (neg_eq_iff_eq_neg.mp hab)).elim
  · exact e.injective (neg_inj.mp hab)


variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

omit [Algebra.FiniteType K A] in
theorem image_mem (red : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (d : F.Data) (u : P.Data) {a : F.P} (ha : a ∈ d.roots) :
    imageRoot u e a ∈ u.roots := by
  obtain ⟨ha0,v,_,hv,hw⟩ := (d.positive _).mp ha
  have hs : e a ∈ u.signedRoots := by
    refine (u.signed_roots red _).mpr ⟨e.map_ne_zero_iff.mpr ha0,ι.tangent v,?_,
      (LeviCheck.Position.tangent_weight_iff hi h a v).mp hw⟩
    exact fun he => hv (ι.inj_tangent hi (he.trans (map_zero _).symm))
  unfold imageRoot
  split
  · assumption
  · next hn => exact ((u.mem_signedRoots _).mp hs).resolve_left hn

omit [Algebra.FiniteType K A] in
theorem abs_pair (red : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (d : F.Data) (u : P.Data) {a : F.P} (ha : a ∈ d.roots) (x : F.P) :
    |Lattice.pair (e x) (u.coroot (imageRoot u e a))| = |Lattice.pair x (d.coroot a)| := by
  have hm := u.reflection _ (image_mem red hi h d u ha)
  have hp := push_coroot h (d.reflection a ha)
  unfold imageRoot at hm ⊢
  split at hm <;> rename_i he
  · rw [ite_eq_left he,hm.unique hp,transpose]
  rw [ite_eq_right he,hm.unique (negate_coroot hp),pair_negative,transpose,abs_neg]

end
end PhaseTwo.HeightLevi
