import PhaseTwo.CartanPieceEnd

/-! # Orthogonality of distinct rational summands in the same height -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]
    [FiniteDimensional K E] [IsGalois K E] (s : GaloisBlock.System K E R I)
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {i : I} (h : (HeightField.action E X).rep.Intertwines
      (HeightField.action E X).rep (s.pr i))
    {J : ℤ → Submodule K R} {ht : I → ℤ} (hj : s.Grade J ht)
variable {j : I} (g : (HeightField.action E X).rep.Intertwines
    (HeightField.action E X).rep (s.pr j))
    (T : s.piece (s.index i) →ₗ[K] s.piece (s.index j))
    (hC : s.Commutant (endomorphisms X J))
include hj hC

theorem hom_zero (hT : (s.pieceRep h).Intertwines (s.pieceRep g) T)
    (he : ht i = ht j) (hn : s.index i ≠ s.index j) : T = 0 := by
  let M := (s.piece (s.index j)).subtype.comp (T.comp (cut s (s.index i)))
  have hm (x) : M x = (T (cut s (s.index i) x)).val := rfl
  have hc : M ∈ endomorphisms X J := by
    constructor
    · apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
      intro v x
      rw [hm,← s.pieceRep_action g,(Bar.FiniteGroup.intertwines_all _ _ _).mp hT,
        (Bar.FiniteGroup.intertwines_all _ _ _).mp (cut_intertwines s h) v x,hm]
    intro m x hx
    by_cases e : ht (s.choose (s.index i)) = m
    · have hb : ht (s.choose (s.index j)) = m := by
        rw [hj.choose_index,← he,← hj.choose_index i,e]
      rw [← hb]
      exact hj.piece_layer _ (T (cut s (s.index i) x)).property
    have hz : cut s (s.index i) x = 0 := Subtype.ext (hj.projection_away _ _ _ hx e)
    rw [hm,hz,map_zero,Submodule.coe_zero]
    exact (J m).zero_mem
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hmem := s.commutant_preserves_piece hC _ ⟨M,hc⟩ x
  change M x.val ∈ s.piece (s.index i) at hmem
  rw [hm,cut_fixed] at hmem
  have hx := (s.mem_piece _ _).mp hmem
  obtain ⟨y,hy⟩ := (T x).property
  rw [← hy] at hx
  have hz := hx.symm.trans (LinearMap.congr_fun (s.projection_orth hn) y)
  exact hy.symm.trans hz

end
end PhaseTwo.WeightBlock
