import CharTwo.SymbolSLCohomology

/-!
# A dominant weight in degree one

Recover a weight of degree one from the independently calculated
nonzero 1-cocycles. This tests the indexing of the representation
theorem on the actual character lattice in characteristic two.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

theorem dominant_of_degree (red : G.Reductive) (d : F.Data) {q : ℕ}
    {x : G.H} (hx : x ∈ G.Hq q) (hn : x ≠ 0) : ∃ i : d.Λ, d.degree i.val = q := by
  obtain ⟨E⟩ := (CharTwo.theoremB K G red F d).cohomological.associated
  let B := E.split d.cartanDegreeGrading G.untwistGrading
  obtain ⟨y,hy⟩ := B.lift.surjective (Untwist.of K G.H x)
  have he : B.lift y ∈ G.untwistGrading.part q := by
    rw [hy,G.untwistGrading_nat]
    exact hx
  have hc : y ∈ d.cartanPiece d.degree q := (B.graded _ _).mp he
  by_contra! hz
  have hy0 : y = 0 := d.cartan_ext (fun i => hc i (hz i))
  rw [hy0,map_zero] at hy
  exact hn ((Untwist.of K G.H).injective (hy.symm.trans (map_zero _).symm))

variable (K)

theorem degree_one {F : (group K).Flag} (d : F.Data) :
    ∃ i : d.Λ, d.degree i.val = 1 := by
  have hx := (cup_degree K 1 (X 0)).mpr (isHomogeneous_X _ _)
  have hn := (cup K).map_ne_zero_iff.mpr (X_ne_zero (0 : Fin 2))
  exact dominant_of_degree (reductive K) d hx hn

end
end CharTwo.SL2
