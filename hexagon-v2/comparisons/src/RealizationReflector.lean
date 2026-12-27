import RealizationDiagonal

/-! # A simple Weyl representative computed on toral operators -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [CharZero L] [AddCommGroup M] [Module L M] (S : Operators d L M)
  (i : Node d)

def rep : (Module.End L M)ˣ :=
  flow (S.nil_rise i) 1 * flow (S.nil_fall i) (-1) * flow (S.nil_rise i) 1

theorem shift_conj {X : Module.End L M} {a : F.P} (hx : IsNilpotent X) (ha : S.Shift a X)
    (y : F.Y) (t : L) :
    conj (flow hx t) (S.H y) = S.H y - (t * (Lattice.pair a y : L)) • X := by
  have h : br X (S.H y) = -((Lattice.pair a y : L) • X) := by rw [br_skew,ha.toral]
  have hz : br X (br X (S.H y)) = 0 := by rw [h,map_neg,map_smul,br_self,smul_zero,neg_zero]
  rw [conj_quadratic hx _ (show br X (br X (br X (S.H y))) = 0 by rw [hz,map_zero]),hz,
    smul_zero,add_zero,h,smul_neg,← mul_smul,sub_eq_add_neg]

theorem rep_middle :
    conj (flow (S.nil_fall i) (-1)) (S.rise i) =
      S.rise i + S.H (d.coroot i.val) - S.fall i := by
  have h : br (S.fall i) (S.rise i) = -S.H (d.coroot i.val) := by
    rw [br_skew,S.cross_self]
  have hh : br (S.fall i) (br (S.fall i) (S.rise i)) = (-2 : L) • S.fall i := by
    rw [h,map_neg,br_skew (S.fall i) (S.H _),neg_neg,(S.fall_shift i).toral,
      neg_pair,(d.reflection _ (nodeRoot i)).1,Int.cast_neg,Int.cast_ofNat]
  have hz : br (S.fall i) (br (S.fall i) (br (S.fall i) (S.rise i))) = 0 := by
    rw [hh,map_smul,br_self,smul_zero]
  rw [conj_quadratic _ _ hz,hh,h,neg_one_smul,neg_neg,← mul_smul,
    show ((-1:L)^2/2) * -2 = -1 by norm_num,neg_one_smul,sub_eq_add_neg]

theorem rep_toral (y : F.Y) :
    conj (S.rep i) (S.H y) = S.H y - (Lattice.pair i.val y : L) • S.H (d.coroot i.val) := by
  have he : conj (flow (S.nil_rise i) 1) (S.rise i) = S.rise i := by
    rw [conj_quadratic _ _ (show br (S.rise i) (br (S.rise i) (br (S.rise i) (S.rise i))) = 0
      by rw [br_self,map_zero,map_zero]),br_self,map_zero,smul_zero,smul_zero,add_zero,add_zero]
  rw [rep,conj_mul,conj_mul,S.shift_conj _ (S.rise_shift i),one_mul,
    map_sub,map_smul,S.rep_middle,S.shift_conj _ (S.fall_shift i),neg_pair,Int.cast_neg,
    neg_mul_neg,one_mul]
  have hh (A B C D : Module.End L M) (c : L) : A - c • B - c • (C+D-B) =
      A - c • C - c • D := by module
  rw [hh,map_sub,map_sub,map_smul,map_smul,he,S.shift_conj _ (S.rise_shift i),
    S.shift_conj _ (S.rise_shift i),(d.reflection _ (nodeRoot i)).1,Int.cast_ofNat]
  module

#print axioms rep_toral
end PhaseTwo.Manuscript.Forms.Construction.Operators
