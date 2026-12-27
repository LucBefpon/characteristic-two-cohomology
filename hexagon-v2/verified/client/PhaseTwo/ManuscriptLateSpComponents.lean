import PhaseTwo.ManuscriptLateSpProduct

/-! # Theorem 12.6, collecting the symplectic components

Pass a full isolated chain to its simply connected Levi factor. On
the complement, reduction of the original equations descends and
there are fewer simple nodes.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC PhaseTwo.Rep PhaseTwo.DerivedCover
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {L : AffineGroup K B} {F : G.Flag} {d : F.Data}
open Blocks

variable {J : L.Flag} {e : J.Data} {ι : L.Hom G} {l : List (Node d)}
  [CharP K 2] [IsAlgClosed K]

theorem factor_model [Algebra.FiniteType K B] (hn : 0 < l.length) (hd : l.Nodup)
    (hc : CartanChain d 2 l) (h : Factor d l.toFinset ι e) :
    Nonempty (L.Isomorphism (group K l.length)) := by
  choose f hf using fun i => (h.region (l.get i)).mp (List.mem_toFinset.mpr (List.get_mem _ i))
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      apply List.nodup_iff_injective_get.mp hd
      rw [← hf,← hf,he]
    intro a
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ((h.region _).mpr ⟨a,rfl⟩))
    exact ⟨i,h.injective ((hf i).trans hi)⟩
  have ht (i j) : off e (f i) (f j) = profile l.length i.val j.val := by
    rw [← entries hc]
    have he := h.entry (f i) (f j)
    rw [hf,hf] at he
    simp only [off,he,hb.1.eq_iff,hd.get_inj_iff]
  obtain ⟨c⟩ := chain hn (Equiv.ofBijective f hb)
    (ManuscriptNormal.coordinates h.semisimple h.simply e) ht
  exact recognize h.semisimple.reductive c

theorem collect (r : ℕ) :
    ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
      {F : G.Flag} (d : F.Data), Fintype.card (Node d) ≤ r → G.Reductive →
      (IsReduced (G.Q ⧸ G.polyD.equations) ∨ IsReduced (A ⧸ Inversion.equations G.σ)) →
      IsProduct G := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A _ _ _ G F d hr red hh
    obtain ⟨hs,hc,hC⟩ := necessary red d hh
    by_cases h : IsEmpty (Node d)
    · exact ⟨[],by simp,rank_zero red (ManuscriptNormal.coordinates hs hc d).1 h⟩
    obtain ⟨i⟩ := not_isEmpty_iff.mp h
    obtain ⟨l,hi,hd,hb,ht⟩ := hC i
    have hl : 0 < l.length := List.length_pos_of_mem hi
    let S := l.toFinset
    have ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0 := by
      intro i h₁ j h₂
      have hj := Finset.mem_compl.mp h₂
      have hne : i ≠ j := fun h => hj (h ▸ h₁)
      have hz : off d i j = 0 := le_antisymm
        (le_of_not_gt fun hp => hj (hb i h₁ j (Finset.mem_univ _) hp))
        (off_nonneg (root_structure K G red F d).1.support _ _)
      apply (cartan_zero _ _).mpr
      rw [off_entry,ite_eq_right hne,hz,sub_zero]
    obtain ⟨B,_,_,_,L,J,e,ι,⟨a⟩⟩ := exists_factor hs hc d S
    obtain ⟨C,_,_,_,P,T,b,κ,⟨k⟩⟩ := exists_factor hs hc d Sᶜ
    obtain ⟨u,_⟩ := factorization hs hc a k ho
    obtain ⟨f⟩ := factor_model hl hd ht a
    have hk : Fintype.card (Node b) < Fintype.card (Node d) :=
      Fintype.card_lt_of_injective_of_notMem k.node k.injective (b := i)
        (fun h => Finset.mem_compl.mp ((k.region i).mpr h) (List.mem_toFinset.mpr hi))
    apply IsProduct.cons hl f _ u
    apply ih _ (lt_of_lt_of_le hk hr) b le_rfl k.semisimple.reductive
    obtain ⟨h₁,h₂⟩ := reduced_iff hs hc a k ho
    exact hh.imp (fun h => (h₁.mp h).2) (fun h => (h₂.mp h).2)
end
end PhaseTwo.ManuscriptLate.Sp
