import PhaseTwo.ManuscriptLateTableaux

/-! # Proposition 12.1, a maximal unstraightened product

Work with a general additive subgroup containing the standard products.
Its inverse image under multiplication by the other factors makes each
consecutive subword a local maximal counterexample.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}

def Better (u v : Word n) : Prop :=
  content u < content v ∨ content u = content v ∧
  (score u < score v ∨ score u = score v ∧ ∀ l, record v ++ l < record u ++ l)

theorem Better.quality_lt {u v : Word n} (h : Better u v) : quality u < quality v := by
  rcases h with hm|⟨hm,hs|⟨hs,hr⟩⟩
  · exact Prod.Lex.left _ _ hm
  · unfold quality
    rw [hm]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hs)
  unfold quality
  rw [hm,hs]
  have hh : record v < record u := by simpa using hr []
  exact Prod.Lex.right _ (Prod.Lex.right _ hh)

theorem Better.context {u v : Word n} (h : Better u v) (p q : Word n) :
    Better (p ++ u ++ q) (p ++ v ++ q) := by
  rcases h with hm|⟨hm,hs|⟨hs,hr⟩⟩
  · left
    simp only [content_append]; omega
  · right
    simp only [content_append,hm,score_append]
    exact ⟨trivial,.inl (by omega)⟩
  right
  simp only [content_append,hm,score_append,hs,record_append,List.append_assoc]
  refine ⟨trivial,.inr ⟨trivial,fun l => ?_⟩⟩
  exact List.Lex.append_left _ (hr _) _

structure Worst (Z : Matrix (Letter n) (Letter n) R) (P : AddSubgroup R) (w : Word n) : Prop where
  legal : Legal w
  bad : value Z w ∉ P
  accepts : ∀ v : Word n, Legal v → degree v = degree w → Better w v → value Z v ∈ P

variable {Z : Matrix (Letter n) (Letter n) R} {P : AddSubgroup R} {w u p q : Word n}

theorem worst (hw : Legal w) (h : value Z w ∉ P) : ∃ v, Worst Z P v := by
  classical
  let s := (words n (degree w)).filter fun v =>
    Legal v ∧ degree v = degree w ∧ value Z v ∉ P
  have hs : w ∈ s := mem_filter.mpr ⟨mem_words w _ hw.bounded,hw,rfl,h⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image s quality ⟨w,hs⟩
  obtain ⟨_,hl,hd,hb⟩ := mem_filter.mp hv
  refine ⟨v,hl,hb,fun u hu he h' => ?_⟩
  by_contra hn
  have hd' := he.trans hd
  exact h'.quality_lt.not_ge (hm u (mem_filter.mpr
    ⟨mem_words u _ (hd' ▸ hu.bounded),hu,hd',hn⟩))

theorem Worst.focus (h : Worst Z P (p ++ u ++ q)) : ∃ Q, Worst Z Q u := by
  let f : R →+ R := ⟨⟨fun x => value Z p*x*value Z q,by simp⟩,by
    intro x y
    simp [mul_add,add_mul]⟩
  have he (w) : f (value Z w) = value Z (p ++ w ++ q) := by
    simp [f,mul_assoc]
  obtain ⟨⟨hp,hu⟩,hq⟩ := ((legal_append _ _).mp h.legal).imp_left (legal_append _ _).mp
  refine ⟨P.comap f,hu,fun hm => h.bad ?_,fun v hv hd hb => ?_⟩
  · rwa [← he]
  change f (value Z v) ∈ P
  rw [he]
  exact h.accepts _ (by rw [legal_append,legal_append];exact ⟨⟨hp,hv⟩,hq⟩)
    (by simp only [degree_append,hd]) (hb.context p q)

theorem Worst.single (h : Worst Z P w) {x : Tile n} (hx : x ∈ w) :
    ∃ Q, Worst Z Q [x] := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hx
  exact Worst.focus (p := p) (q := q) (u := [x]) (by simpa using h)

theorem single_legal {x : Tile n} : Legal [x] ↔ Proper x := by simp [Legal]
theorem double_legal {x y : Tile n} : Legal [x,y] ↔ Proper x ∧ Proper y := by simp [Legal]

theorem Worst.one {x : Tile n} (h : Worst Z P [x]) : Proper x := single_legal.mp h.legal

theorem Worst.two {x y : Tile n} (h : Worst Z P [x,y]) :
    Proper x ∧ Proper y := double_legal.mp h.legal

end
end PhaseTwo.ManuscriptLate.Minors
