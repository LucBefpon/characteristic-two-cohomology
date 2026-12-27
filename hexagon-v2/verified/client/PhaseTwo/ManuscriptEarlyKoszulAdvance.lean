import PhaseTwo.ManuscriptEarlyKoszulStrict

/-! # Lifting one free term of a multisection resolution -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.Vertex.Regular AddMonoidAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {R : RingParts K A I} {H : ℤ → B → Prop}

namespace Filtered
variable {Dg : Filtered R B H} {m n p : ℤ} {a b : D I} {X Y Z : Slots I}
  {x y : X.idx → B} {f : Arrow R X Y} {g : X.idx → Y.idx → B}

variable [Fintype I] {r : ℕ} {U : Slots I}
  {k : Arrow R U X} {l : U.idx → X.idx → B}

structure Advance (T : Dg.Term r) where
  U : Slots I
  k : Arrow R U T.X
  l : U.idx → T.X.idx → B
  stage : Stage R (r+1) k
  next : Leads r k T.f
  lift : Dg.Lifts k l
  cycle : ∀ i, action T.g B (l i) = 0

namespace Advance
variable {T : Dg.Term r} (P : Advance T)

theorem complex (x : P.U.idx → B) : action T.g B (action P.l B x) = 0 := by
  rw [action_comp]
  funext i
  simp only [action_apply,P.cycle,Pi.zero_apply,zero_smul,Finset.sum_const_zero]

theorem onto : Dg.Strict P.U T.X P.l (fun y => action T.g B y = 0) :=
  strict T.stage P.next T.lift P.lift P.cycle

def term : Dg.Term (r+1) where
  X := P.U
  Y := T.X
  f := P.k
  g := P.l
  stage := P.stage
  lift := P.lift
  pred y := action T.g B y = 0
  cycle := P.complex
  cover := P.onto

end Advance

theorem Term.advance_exists (T : Dg.Term r) (hn : Next R r) : Nonempty (Advance T) := by
  obtain ⟨U,k,hp,hc,hl,hm⟩ := hn T.f T.stage
  have h (i : U.idx) : ∃ y, Dg.Represents T.X (U.deg i) (k.col i) y ∧ action T.g B y = 0 := by
    obtain ⟨x,hx⟩ := Dg.represents_exists (k.mem i)
    have hdeg : Dg.degree (U.deg i) ≠ 0 := by
      refine (Dg.positive (U.nn i) ?_).ne'
      intro he
      have hh := hp i
      rw [he,map_zero] at hh
      omega
    have he := T.lift.lower_image (hc i) hx
    obtain ⟨v,hv,hv'⟩ := T.cover _ _ _ hdeg he (T.cycle x)
    exact ⟨_,hx.correct hv,by rw [map_sub,hv',sub_self]⟩
  choose l h₁ h₂ using h
  exact ⟨⟨U,k,l,.step T.stage hp hc hl hm,hl,h₁,h₂⟩⟩

def Term.advance (T : Dg.Term r) (hn : Next R r) : Advance T :=
  Classical.choice (T.advance_exists hn)

def sequence (Dg : Filtered R B H) (hs : ∀ r, Next R r) : (r : ℕ) → Dg.Term r
  | 0 => Dg.originTerm
  | r+1 => ((sequence Dg hs r).advance (hs r)).term

end Filtered

end
end PhaseTwo.Manuscript.Koszul
