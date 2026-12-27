import PhaseTwo.ACPieceRules

/-! # The ordered short-root product on the spin sections -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


section
omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem fold_0 (pos : Bool) (t : K) (x : Vec K) :
    Piece.merged.act pos t (Piece.fourth.act pos t x) =
      (if pos then Letter.sp else Letter.sm).act t x := by
  cases pos <;> funext n <;> fin_cases n <;> simp [Letter.act,Piece.act] <;> ring

theorem fold_1 (pos : Bool) (t : K) (x : Vec K) :
    Piece.first.act pos t (Piece.third.act pos t (Piece.fourth.act pos t x)) =
      (if pos then Letter.sp else Letter.sm).act t x := by
  cases pos <;> funext n <;> fin_cases n <;> simp [Letter.act,Piece.act] <;> ring

theorem fold_2 (pos : Bool) (t : K) (x : Vec K) :
    Piece.third.act pos t (Piece.first.act pos t (Piece.fourth.act pos t x)) =
      (if pos then Letter.sp else Letter.sm).act t x := by
  cases pos <;> funext n <;> fin_cases n <;> simp [Letter.act,Piece.act] <;> ring

theorem fold_3 (pos : Bool) (t : K) (x : Vec K) :
    Piece.third.act pos t (Piece.fourth.act pos t (Piece.first.act pos t x)) =
      (if pos then Letter.sp else Letter.sm).act t x := by
  cases pos <;> funext n <;> fin_cases n <;> simp [Letter.act,Piece.act] <;> ring

end

variable {i m j k : Node d} {p : d.RootGroups} {f : Vec A}

omit [Algebra.FiniteType K A] in

theorem SpinTable.column (h : SpinTable p i m j k f) {L : List (Node d)}
    (ho : SpinOrder i j k L) : (generators p m L).FieldColumn f := by
  intro l t x
  cases l with
  | sm =>
    rw [gen_short_minus]
    rcases ho with ⟨e,rfl⟩ | ⟨e,rfl|rfl|rfl⟩
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.merged e).minus,(h.fourth).minus,fold_0,Bool.false_eq_true,ite_false]
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.first e).minus,(h.third e).minus,(h.fourth).minus,fold_1,Bool.false_eq_true,ite_false]
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.third e).minus,(h.first e).minus,(h.fourth).minus,fold_2,Bool.false_eq_true,ite_false]
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.third e).minus,(h.fourth).minus,(h.first e).minus,fold_3,Bool.false_eq_true,ite_false]
  | sp =>
    rw [gen_short_plus]
    rcases ho with ⟨e,rfl⟩ | ⟨e,rfl|rfl|rfl⟩
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.merged e).plus,(h.fourth).plus,fold_0,ite_true]
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.first e).plus,(h.third e).plus,(h.fourth).plus,fold_1,ite_true]
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.third e).plus,(h.first e).plus,(h.fourth).plus,fold_2,ite_true]
    · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc,
        (h.third e).plus,(h.fourth).plus,(h.first e).plus,fold_3,ite_true]
  | lm => rw [gen_long_minus,h.middle.minus]; rfl
  | lp => rw [gen_long_plus,h.middle.plus]; rfl


end
end CharTwo.PhaseTwo.AC
