import PhaseTwo.CartanIntrinsic
import PhaseTwo.GaloisVectorField

/-! # Extending endomorphisms of one Galois orbit by zero -/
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

def cut (s : GaloisBlock.System K E R I) (a : s.Index) : R →ₗ[K] s.piece a :=
  (s.projection a).rangeRestrict

omit [IsGalois K E] in
theorem cut_apply (a : s.Index) (x : R) : (cut s a x).val = s.projection a x := rfl

theorem cut_fixed (a : s.Index) (x : s.piece a) : cut s a x.val = x :=
  Subtype.ext ((s.mem_piece _ _).mp x.property)

def insert : Module.End K R :=
  (s.piece (s.index i)).subtype.comp (T.comp (cut s (s.index i)))

omit [IsGalois K E] in
theorem insert_apply (x : R) : insert s T x = (T (cut s (s.index i) x)).val := rfl

theorem insert_piece (x : s.piece (s.index i)) : insert s T x.val = (T x).val := by
  rw [insert_apply,cut_fixed]

theorem cut_intertwines : X.rep.Intertwines (s.pieceRep h) (cut s (s.index i)) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  apply Subtype.ext
  rw [s.pieceRep_action,cut_apply,cut_apply]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp (s.projection_rational h) v x

theorem insert_intertwines (hT : (s.pieceRep h).Intertwines (s.pieceRep h) T) :
    X.rep.Intertwines X.rep (insert s T) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  rw [insert_apply,← s.pieceRep_action h,(Bar.FiniteGroup.intertwines_all _ _ _).mp hT,
    (Bar.FiniteGroup.intertwines_all _ _ _).mp (cut_intertwines s h) v x,insert_apply]

include hj in
theorem insert_preserves (m : ℤ) (x : R) (hx : x ∈ J m) : insert s T x ∈ J m := by
  by_cases hm : ht (s.choose (s.index i)) = m
  · rw [← hm]
    exact hj.piece_layer _ (T (cut s (s.index i) x)).property
  have hz : cut s (s.index i) x = 0 := Subtype.ext (hj.projection_away _ _ _ hx hm)
  rw [insert_apply,hz,map_zero,Submodule.coe_zero]
  exact (J m).zero_mem

end
end PhaseTwo.WeightBlock
