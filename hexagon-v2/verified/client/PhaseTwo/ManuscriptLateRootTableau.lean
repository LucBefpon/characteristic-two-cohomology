import PhaseTwo.ManuscriptLatePfInvariants

/-! # Proposition 12.1, square roots of initial monomials

For products of ordinary symmetric minors every even signature
comes from doubling a tableau. First remove repeated columns. Then
pair the remaining columns by height, using the diagonal exponents.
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
variable {w v : Word n} {t j : ℕ}
variable {l : Pf.Text n}

theorem ordered_once (hl : (columns (Pf.duplicate l)).Pairwise Before) : l.Pairwise Before := by
  induction l with
  | nil => simp
  | cons I l ih =>
    change (I::I::columns (Pf.duplicate l)).Pairwise Before at hl
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp hl).2
    exact List.pairwise_cons.mpr ⟨fun J hj => hh J (Pf.in_doubled.mpr hj),ih ht⟩

theorem doubled_diag (l : Pf.Text n) (j : ℕ) :
    signature (Pf.duplicate l) (.inr j) = countBelow l (2*n) j := by
  induction l with
  | nil => simp [Pf.duplicate,signature,countBelow,total]
  | cons I l ih =>
    rw [show signature (Pf.duplicate (I::l)) = label I I + signature (Pf.duplicate l) from rfl,
      Finsupp.add_apply,ih,count_cons,below_all,label,Finsupp.add_apply,Finsupp.add_apply,
      mark_diag,shape_diag,zero_add,add_zero]

theorem by_height (hv : Pf.Valid l) (ho : l.Pairwise Before)
    (he : ∀ j, Even (countBelow l (2*n) j)) :
    ∃ v : Word n, columns v = l ∧ Legal v := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨[],rfl,by simp [Legal]⟩
  | singleton I =>
    have hn := even_iff_two_dvd.mp (he 0)
    rw [count_cons,below_all,ite_eq_left (hv _ List.mem_cons_self)] at hn
    exact (by decide : ¬ 2 ∣ 1) hn |>.elim
  | cons_cons I H l ih _ =>
    have hc : I.card = H.card := by
      have hh := List.pairwise_cons.mp ho
      have hle := (hh.1 H List.mem_cons_self).1
      by_contra hn
      have hlt := lt_of_le_of_ne hle (Ne.symm hn)
      have hz : countBelow (H::l) (2*n) H.card = 0 := by
        have h := count_pos hh.2 (2*n) H.card
        rw [below_all] at h
        omega
      have h := even_iff_two_dvd.mp (he H.card)
      rw [count_cons,below_all,ite_eq_left hlt,hz] at h
      omega
    have hh (j) : Even (countBelow l (2*n) j) := by
      have h := even_iff_two_dvd.mp (he j)
      rw [count_cons,count_cons,below_all,below_all,hc] at h
      apply even_iff_two_dvd.mpr
      split at h <;> omega
    obtain ⟨v,rfl,hl⟩ := ih (fun J hj => hv J (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
      (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).2 hh
    exact ⟨(I,H)::v,rfl,(legal_cons _).mpr ⟨⟨hv _ List.mem_cons_self,hc⟩,hl⟩⟩

theorem doubled_indices (hw : Legal w) :
    degree (Pf.duplicate (columns w)) = degree w + degree w ∧
    height (Pf.duplicate (columns w)) = height w + height w ∧
    signature (Pf.duplicate (columns w)) = signature w + signature w := by
  induction w with
  | nil => simp [Pf.duplicate,columns,degree,height,signature]
  | cons x w ih =>
    obtain ⟨⟨_,hc⟩,hw'⟩ := (legal_cons _).mp hw
    obtain ⟨hd,ht,he⟩ := ih hw'
    rw [show Pf.duplicate (columns (x::w)) =
      (x.1,x.1)::(x.2,x.2)::Pf.duplicate (columns w) from rfl]
    refine ⟨?_,?_,?_⟩
    · change x.1.card + (x.2.card + degree (Pf.duplicate (columns w))) =
        x.1.card + degree w + (x.1.card + degree w)
      omega
    · change tileDegree x.1 x.1 + (tileDegree x.2 x.2 + height (Pf.duplicate (columns w))) =
        tileDegree x.1 x.2 + height w + (tileDegree x.1 x.2 + height w)
      simp only [tileDegree,hc,ht]
      omega
    change label x.1 x.1 + (label x.2 x.2 + signature (Pf.duplicate (columns w))) =
      label x.1 x.2 + signature w + (label x.1 x.2 + signature w)
    simp only [label,hc,he]
    ac_rfl

theorem root_tableau (x : Tableau n r) (he : ∀ a, Even (signature x.val a)) :
    ∃ y : Tableau n r, degree x.val = degree y.val + degree y.val ∧
      height x.val = height y.val + height y.val ∧
      signature x.val = signature y.val + signature y.val := by
  obtain ⟨w,hw⟩ := x
  obtain ⟨l,rfl⟩ := Pf.paired_word hw.ordered (Pf.paired_of_even hw.legal (fun _ _ => he _))
  have hv : Pf.Valid l := fun I hi => positive_columns hw.legal I (Pf.in_doubled.mpr hi)
  have ho := ordered_once hw.ordered
  have hh (j) : Even (countBelow l (2*n) j) := by rw [← doubled_diag]; exact he _
  obtain ⟨w,rfl,hl⟩ := by_height hv ho hh
  exact ⟨⟨w,hl,fun I hi => hw.good I (Pf.in_doubled.mpr hi),ho⟩,doubled_indices hl⟩

end
end PhaseTwo.ManuscriptLate.Minors
