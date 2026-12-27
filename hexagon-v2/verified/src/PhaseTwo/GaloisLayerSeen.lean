import PhaseTwo.GaloisLayerCut

/-! # Detection by a nonzero symbol in a prescribed layer summand -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (a : Layers V R)

abbrev Label (a : Layers V R) := Σ q : ℕ, Σ m : ℤ, (a q m).I

def Seen (B : Submodule K M) (l : Label a) : Prop :=
  ∃ x : R l.1 l.2.1, x.val ∈ B ∧
    project (R l.1 (l.2.1-1)) (R l.1 l.2.1) x ∈ (a l.1 l.2.1).space l.2.2 ∧
    project (R l.1 (l.2.1-1)) (R l.1 l.2.1) x ≠ 0

def Appears (P Q : Submodule K M) (l : Label a) : Prop :=
  Seen a Q l ∧ ¬ Seen a P l

theorem seen_mono (h : P ≤ Q) {l : Label a} : Seen a P l → Seen a Q l := by
  rintro ⟨x,hx,hz,hn⟩
  exact ⟨x,h hx,hz,hn⟩

theorem unseen (l : Label a) : ¬ Seen a ⊥ l := by
  rintro ⟨x,hx,_,hn⟩
  exact hn ((project_zero x).mpr ((Submodule.mem_bot K).mp hx ▸ Submodule.zero_mem _))

theorem seen_level (l : Label a) : Seen a (R l.1 l.2.1) l := by
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((a l.1 l.2.1).nonzero l.2.2)
  obtain ⟨x,rfl⟩ := project_onto _ _ z
  exact ⟨x,x.property,hz,hn⟩

theorem seen_cut (q : ℕ) (m : ℤ) (S : Finset (a q m).I) (i : (a q m).I) :
    Seen a ((a q m).cut S) ⟨q,m,i⟩ ↔ i ∈ S := by
  constructor
  · rintro ⟨x,⟨_,hx⟩,hz,hn⟩
    by_contra hi
    exact hn (Submodule.disjoint_def.mp ((a q m).partSum_disjoint hi) _ hz hx)
  intro hi
  obtain ⟨x,_,hz,hn⟩ := seen_level a ⟨q,m,i⟩
  exact ⟨x,⟨x.property,(Finset.le_sup (f := (a q m).space) hi) hz⟩,hz,hn⟩

include b

theorem Basis.degree_eq {q p : ℕ} {x : M} (hx : x ∈ D q) (hy : x ∈ D p) (hn : x ≠ 0) :
    q = p := by
  rcases lt_trichotomy q p with h|h|h
  · exact (hn ((b.sum.fixes p x hy).symm.trans (LinearMap.mem_ker.mp (b.sum.lower p q h hx)))).elim
  · exact h
  exact (hn ((b.sum.fixes q x hx).symm.trans (LinearMap.mem_ker.mp (b.sum.lower q p h hy)))).elim

theorem seen_degree (l : Label a) (q : ℕ) : Seen a (D q) l ↔ l.1 = q := by
  constructor
  · rintro ⟨x,hx,_,hn⟩
    apply b.degree_eq (b.le _ _ x.property) hx
    intro he
    exact hn ((project_zero x).mpr (he ▸ Submodule.zero_mem _))
  rintro rfl
  exact seen_mono a (b.le _ _) (seen_level a l)

theorem appears_cut (q : ℕ) (m : ℤ) (S : Finset (a q m).I) (i : (a q m).I) (hi : i ∉ S)
    (l : Label a) : Appears a ((a q m).cut S) ((a q m).cut (insert i S)) l ↔ l = ⟨q,m,i⟩ := by
  constructor
  · rintro ⟨h,h'⟩
    rcases l with ⟨p,n,j⟩
    have he : p = q := (seen_degree b a _ q).mp
      (seen_mono a (le_trans ((a q m).cut_le _) (b.le q m)) h)
    subst p
    have hn : n = m := by
      rcases lt_trichotomy n m with ht|ht|ht
      · apply (h' _).elim
        have hl : R q (m-1) ≤ (a q m).cut S := by
          refine le_trans ((a q m).cut_empty (b.mono q (by omega))).ge ?_
          exact (a q m).cut_mono (Finset.empty_subset _)
        exact seen_mono a (le_trans (b.mono q (show n ≤ m-1 by omega)) hl)
          (seen_level a ⟨q,n,j⟩)
      · exact ht
      obtain ⟨x,hx,_,hz⟩ := h
      exact (hz ((project_zero x).mpr (b.mono q (show m ≤ n-1 by omega)
        ((a q m).cut_le _ hx)))).elim
    subst n
    have hj := (seen_cut a q m (insert i S) j).mp h
    have e := (Finset.mem_insert.mp hj).resolve_right (mt (seen_cut a q m S j).mpr h')
    rw [e]
  rintro rfl
  exact ⟨(seen_cut a q m _ _).mpr (Finset.mem_insert_self _ _),mt (seen_cut a q m _ _).mp hi⟩

end PhaseTwo.GaloisLayer
