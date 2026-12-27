import PhaseTwo.ACSix

/-! # The seventh coordinate and the exceptional column -/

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


variable {s m : Node d} {p : d.RootGroups} {f : Vec A} {w : A}

def fill (f : Vec A) (w : A) : Vec A := ![f 0,f 1,f 2,w,w,f 5,f 6,f 7]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem equal_squares (sep : G.separating) {x y : A} (h : x^2 = y^2) : x = y := by
  apply sep
  intro g
  apply frobenius_inj K 2
  change g.eval x ^ 2 = g.eval y ^ 2
  rw [← map_pow,← map_pow,h]

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem HexTable.middle (h : HexTable p s m f) (sep : G.separating) (hw : w^2 = six f) (t : K) :
    G.regularL ((rootAt p s).plus.u t) w = w + t • f 5 ∧
    G.regularL ((rootAt p s).minus.u t) w = w + t • f 2 ∧
    G.regularL ((rootAt p m).plus.u t) w = w ∧
    G.regularL ((rootAt p m).minus.u t) w = w := by
  refine ⟨equal_squares sep ?_,equal_squares sep ?_,equal_squares sep ?_,equal_squares sep ?_⟩
  · rw [← left_sq,AffineGroup.add_sq K,hw,(h.short t).1]
  · rw [← left_sq,AffineGroup.add_sq K,hw,(h.short t).2]
  · rw [← left_sq,hw,(h.long t).1]
  rw [← left_sq,hw,(h.long t).2]

omit [Algebra.FiniteType K A] in
theorem HexTable.column (h : HexTable p s m f) (sep : G.separating) (hw : w^2 = six f) :
    (generators p m [s]).FieldColumn (fill f w) := by
  intro l t x
  obtain ⟨su,sd,mu,md⟩ := h.middle sep hw t
  cases l with
  | sm =>
    rw [gen_short_minus,List.map_singleton,List.prod_singleton]
    funext n
    fin_cases n <;> simp [Letter.act,fill,evaluate,act_eval,h.s7.down,h.s7.lower,h.s1.down,
      h.s1.lower,h.s5.down,h.s5.lower,sd]
  | sp =>
    rw [gen_short_plus,List.map_singleton,List.prod_singleton]
    funext n
    fin_cases n <;> simp [Letter.act,fill,evaluate,act_eval,h.s7.up,h.s7.raise,h.s1.up,
      h.s1.raise,h.s5.up,h.s5.raise,su]
  | lm =>
    rw [gen_long_minus]
    funext n
    fin_cases n <;> simp [Letter.act,fill,evaluate,act_eval,h.m7.down,h.m0.down,h.m6.down,
      h.m6.lower,h.m2.down,h.m2.lower,md]
  | lp =>
    rw [gen_long_plus]
    funext n
    fin_cases n <;> simp [Letter.act,fill,evaluate,act_eval,h.m7.up,h.m0.up,h.m6.up,
      h.m6.raise,h.m2.up,h.m2.raise,mu]

theorem HexFamily.fill_initial (h : HexFamily p s m f) (red : G.Reductive)
    (hw : w^2 = six f) : evaluate (1 : G.Point K) (fill f w) = lastVector K := by
  have he (n : Fin 8) : (1 : G.Point K).eval (f n) = lastVector K n :=
    congrFun (h.initial red) n
  have hz : (1 : G.Point K).eval w = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← map_pow,hw]
    simp only [six,map_add,map_mul,he]
    simp [lastVector]
  funext n
  fin_cases n <;> simp [evaluate,fill,he,hz,lastVector]

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem fill_form {w : A} (hw : w^2 = six f) : form (fill f w) = six f + six f := by
  change six f + w*w = _
  rw [← pow_two,hw]

end
end CharTwo.PhaseTwo.AC
