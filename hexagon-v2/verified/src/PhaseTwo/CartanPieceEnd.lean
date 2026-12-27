import PhaseTwo.CartanPieceOperator

/-!
# The full endomorphism ring of an individual orbit summand

Every rational endomorphism of the piece preserves height automatically.
Extend by zero on the remaining summands and apply the scalar criterion.
-/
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
    (T : Module.End K (s.piece (s.index i)))
variable (hC : s.Commutant (endomorphisms X J))
include hj hC

theorem scalar_iff_end :
    (s.pieceRep h).Intertwines (s.pieceRep h) T ↔
      ∃! c : s.field i, s.fieldAction i c = T := by
  constructor
  · intro ht
    have hm : T ∈ (s.fieldAction i).range := by
      apply (s.fieldAction_range hC i T).mpr
      exact ⟨⟨insert s T,insert_intertwines s h T ht,insert_preserves s hj T⟩,
        fun x => (insert_piece s T x).symm⟩
    obtain ⟨c,hc⟩ := hm
    exact ⟨c,hc,fun b hb => s.fieldAction_injective i (hb.trans hc.symm)⟩
  rintro ⟨c,rfl,_⟩
  exact s.fieldAction_intertwines h c

theorem end_iso (ht : (s.pieceRep h).Intertwines (s.pieceRep h) T) (hn : T ≠ 0) :
    ∃ U : Module.End K (s.piece (s.index i)),
      (s.pieceRep h).Intertwines (s.pieceRep h) U ∧ U*T = 1 ∧ T*U = 1 := by
  obtain ⟨c,rfl,_⟩ := (scalar_iff_end s h hj T hC).mp ht
  have hc : c ≠ 0 := fun hz => hn (by rw [hz,map_zero])
  exact ⟨s.fieldAction i c⁻¹,s.fieldAction_intertwines h _,
    by rw [← map_mul,inv_mul_cancel₀ hc,map_one],by rw [← map_mul,mul_inv_cancel₀ hc,map_one]⟩

theorem indecomposable (ht : (s.pieceRep h).Intertwines (s.pieceRep h) T)
    (hi : T.comp T = T) : T = 0 ∨ T = 1 := by
  by_cases hn : T = 0
  · exact Or.inl hn
  obtain ⟨U,_,he,_⟩ := end_iso s h hj T hC ht hn
  have hx : T*T = T := hi
  right
  have hx' := congrArg (U * ·) hx
  rwa [← mul_assoc,he,one_mul] at hx'

end
end PhaseTwo.WeightBlock
