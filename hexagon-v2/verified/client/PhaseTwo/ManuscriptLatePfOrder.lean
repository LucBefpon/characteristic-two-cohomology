import PhaseTwo.ManuscriptLatePfImprove

/-! # Proposition 12.1, the straightening order for principal minors

Duplicating each column embeds this order in the one used for
ordinary minors. We use the same embedding later for independence.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable {L L' Q T : Text n}

def duplicate (L : Text n) : Word n := L.map fun I => (I,I)

theorem recover (L : Text n) : (duplicate L).map Prod.fst = L := by simp [duplicate,Function.comp_def]

@[simp] theorem dup_append (L T : Text n) :
    duplicate (L ++ T) = duplicate L ++ duplicate T := by simp [duplicate]
@[simp] theorem dup_boxes (L : Text n) : Minors.degree (duplicate L) = Boxes L := by
  simp [Minors.degree,duplicate,Boxes,Function.comp_def]
@[simp] theorem dup_weight (L : Text n) : content (duplicate L) = 2 * Weight L := by
  induction L with
  | nil => simp [content,duplicate,Weight]
  | cons I L ih =>
    change mass I + mass I + content (duplicate L) = 2 * (mass I + Weight L)
    omega

@[simp] theorem valid_append (L T : Text n) : Valid (L ++ T) ↔ Valid L ∧ Valid T := by
  simp only [Valid,List.mem_append,or_imp,forall_and]
@[simp] theorem boxes_append (L T : Text n) : Boxes (L ++ T) = Boxes L + Boxes T := by
  simp [Boxes]
@[simp] theorem val_append (P : Mat n R) (v : Letter n → R) (L T : Text n) :
    valAt P v (L ++ T) = valAt P v L * valAt P v T := by simp [valAt]

theorem Valid.legal (h : Valid L) : Legal (duplicate L) := by
  rintro _ hx
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp hx
  exact ⟨h I hi,rfl⟩

theorem Valid.finite (h : Valid L) :
    L ∈ (words n (Boxes L)).image (List.map Prod.fst) :=
  mem_image.mpr ⟨_,mem_words (duplicate L) _ (by simpa using h.legal.bounded),recover _⟩

structure Counter (P : Mat n R) (v : Letter n → R) (M : AddSubgroup R) (L : Text n) : Prop where
  legal : Valid L
  bad : valAt P v L ∉ M
  accepts : ∀ T : Text n, Valid T → Boxes T = Boxes L → Better (duplicate L) (duplicate T) →
    valAt P v T ∈ M

theorem counter (hl : Valid L) (h : valAt P v L ∉ M) :
    ∃ T, Counter P v M T := by
  classical
  let s := ((words n (Boxes L)).image (List.map Prod.fst)).filter fun T =>
    Valid T ∧ Boxes T = Boxes L ∧ valAt P v T ∉ M
  have hs : L ∈ s := mem_filter.mpr ⟨hl.finite,hl,rfl,h⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image s (fun q => quality (duplicate q)) ⟨L,hs⟩
  obtain ⟨_,hv,he,hb⟩ := mem_filter.mp ht
  refine ⟨T,hv,hb,fun u hu hd h' => ?_⟩
  by_contra hn
  have hd' := hd.trans he
  exact h'.quality_lt.not_ge (hm u (mem_filter.mpr
    ⟨hd' ▸ hu.finite,hu,hd',hn⟩))

theorem Counter.focus (h : Counter P v M (Q ++ L ++ T)) : ∃ N, Counter P v N L := by
  let f : R →+ R := ⟨⟨fun x => valAt P v Q*x*valAt P v T,by simp⟩,by
    intro x y
    simp [mul_add,add_mul]⟩
  have he (w) : f (valAt P v w) = valAt P v (Q ++ w ++ T) := by simp [f,mul_assoc]
  obtain ⟨⟨hp,hu⟩,hq⟩ := ((valid_append _ _).mp h.legal).imp_left (valid_append _ _).mp
  refine ⟨M.comap f,hu,fun hm => h.bad ?_,fun u hv hd hb => ?_⟩
  · rwa [← he]
  change f (valAt P v u) ∈ M
  rw [he]
  exact h.accepts _ (by simp only [valid_append,hp,hv,hq,and_self])
    (by simp only [boxes_append,hd]) (by simp only [dup_append]; exact hb.context _ _)

theorem Counter.single (h : Counter P v M L) (hi : I ∈ L) :
    ∃ N, Counter P v N [I] := by
  obtain ⟨Q,T,rfl⟩ := List.append_of_mem hi
  exact Counter.focus (Q := Q) (T := T) (L := [I]) (by simpa using h)

theorem val_one (P : Mat n R) (v : Letter n → R) (I : Col n) :
    valAt P v [I] = (extended P v).atSet I := by simp [valAt]

theorem val_two (P : Mat n R) (v : Letter n → R) (I H : Col n) :
    valAt P v [I,H] = (extended P v).atSet I * (extended P v).atSet H := by
  rw [val_cons,val_one]

end
end PhaseTwo.ManuscriptLate.Pf
