import PhaseTwo.ManuscriptLinearTableau

/-! # Section 12, recovering a bitableau from the exponent of its flag monomial -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


def code (l : Pairs n) : Exponent n := ((tableau l).map mark).sum

theorem entry_count (l : List (Col n)) (a : Letter n) (j : ℕ) (ha : a.val ≠ 2*j) :
    countAt l a j = (l.map mark).sum (.inl (a,j)) := by
  induction l with
  | nil => simp [countAt,total]
  | cons I l ih =>
    simp only [countAt,total,List.map_cons,List.sum_cons,Finsupp.add_apply,mark_entry _ _ _ ha] at *
    rw [ih]

theorem absent (l : Pairs n) (i : Fin n) (j : ℕ) : countAt (tableau l) (e i) j = 0 := by
  have h (I) (hi : I ∈ tableau l) : occurs I (e i) j = 0 := by
    obtain ⟨T,rfl⟩ := columns_f l I hi
    simp [occurs]
  have he := List.map_congr_left (l := tableau l) (g := fun _ => 0) h
  simp only [countAt,total,he]
  simp

variable {l l' : Pairs n}

theorem recover_tableau (h : Ordered l) (h' : Ordered l') (he : code l = code l') :
    tableau l = tableau l' := by
  apply recover h.positive h'.positive h.chain h'.chain
  intro t j
  rw [← totals,← totals]
  apply sum_congr rfl
  intro a _
  rcases letter a with ha|ha
  · rw [ha,absent,absent]
  have hn : a.val ≠ 2*j := by
    have hh := congrArg Fin.val ha
    simp only [f] at hh
    omega
  rw [entry_count _ _ _ hn,entry_count _ _ _ hn]
  exact congrArg (fun v : Exponent n => v (.inl (a,j))) he

theorem strip_top (h : Ordered l) :
    (tableau l).filter (fun I => decide (I.card < n)) = ordinary l := by
  rw [tableau,List.filter_append,List.filter_replicate_of_neg,List.nil_append]
  · exact List.filter_eq_self.mpr fun _ hi => decide_eq_true (h.strict hi).2
  simp [topCol,card_image_of_injective _ finj]

theorem recover_pair (hp : l.map pos = l'.map pos) (hn : l.map neg = l'.map neg) : l = l' := by
  induction l generalizing l' with
  | nil => simpa using hp
  | cons x l ih =>
    cases l' with
    | nil => simp at hp
    | cons y m =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at hp hn
      have h₁ := congrArg (image idx) hp.1
      have h₂ := congrArg (image idx) hn.1
      simp only [pos,neg,idx_right,compl_inj_iff] at h₁ h₂
      exact congrArg₂ List.cons (Prod.ext h₁ h₂) (ih hp.2 hn.2)

theorem code_inj {x y : Standard n} (he : code x.val = code y.val) : x = y := by
  have h := recover_tableau x.property y.property he
  have hu : ordinary x.val = ordinary y.val := by
    rw [← strip_top x.property,← strip_top y.property,h]
  have hl := congrArg List.length hu
  simp only [ordinary,List.length_append,List.length_reverse,List.length_map] at hl
  obtain ⟨ha,hb⟩ := List.append_inj hu
    (by simp only [List.length_reverse,List.length_map];omega)
  exact Subtype.ext (recover_pair hb (List.reverse_inj.mp ha))

theorem code_nil : code ([] : Pairs n) = 0 := by simp [code,extra,ordinary,tableau]

theorem code_cons (x : Pair n) (l : Pairs n) :
    code (x::l) = (mark (pos x) + (x.1.card-1) • mark (topCol n) + mark (neg x)) + code l := by
  simp only [code,tableau,ordinary,List.map_append,List.map_reverse,List.map_replicate,List.sum_append,
    List.sum_reverse,List.sum_replicate,extra,List.map_cons,List.sum_cons,add_smul]
  ac_rfl

end
end PhaseTwo.ManuscriptLate.LinearCone
