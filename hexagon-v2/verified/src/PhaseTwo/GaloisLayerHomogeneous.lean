import PhaseTwo.GaloisLayerFull

/-! # Gradedness of the stages including their intersections with each degree -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (z : Layers V R)
open GroundFiltration

variable {z} (F : Filtration z (cutoff D) T)
include b

theorem Filtration.shape (n : ℕ) :
    ∃ (q : ℕ) (P : Submodule K M), P ≤ D q ∧ F.stage n = cutoff D q ⊔ P := by
  induction n with
  | zero => exact ⟨0,⊥,bot_le,by rw [F.zero,cutoff_zero,bot_sup_eq]⟩
  | succ n ih =>
    rcases (F.step n).2.2 with h|⟨l,_,_,S,_,_,h⟩
    · rw [← h]
      exact ih
    exact ⟨l.1,_,le_trans ((z _ _).cut_le _) (b.le _ _),h⟩

theorem Basis.above {q i : ℕ} (h : q < i) (hp : P ≤ D q) :
    cutoff D q ⊔ P ≤ LinearMap.ker (b.sum.π i) :=
  sup_le (Finset.sup_le fun _ hj => b.sum.lower _ _
    (lt_trans (Finset.mem_range.mp hj) h)) (le_trans hp (b.sum.lower _ _ h))

theorem Filtration.projections (n i : ℕ) {x : M} (hx : x ∈ F.stage n) :
    b.sum.π i x ∈ F.stage n := by
  have hD := b.sum.projects i x (F.le n hx)
  obtain ⟨q,P,hp,he⟩ := F.shape b n
  rw [he] at hx ⊢
  rcases lt_trichotomy i q with h|rfl|h
  · exact (le_trans (Finset.le_sup (f := D) (Finset.mem_range.mpr h)) le_sup_left) hD
  · exact (show P ≤ cutoff D i ⊔ P from le_sup_right)
      (projects (b.sum.π i) (b.cutoff_ker _) (fun y hy => b.sum.fixes _ y (hp hy)) hx)
  rw [LinearMap.mem_ker.mp (b.above h hp hx)]
  exact Submodule.zero_mem _

theorem Filtration.homogeneous (n : ℕ) :
    F.stage n = ⨆ i, F.stage n ⊓ D i := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun _ => inf_le_left)
  obtain ⟨S,hS⟩ := b.sum.full x (F.le _ hx)
  rw [← hS]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact (le_iSup (fun i => F.stage n ⊓ D i) i)
    ⟨F.projections b n i hx,b.sum.projects i x (F.le _ hx)⟩

theorem Basis.current {q : ℕ} (hp : P ≤ D q) :
    (cutoff D q ⊔ P) ⊓ D q = P := by
  refine le_antisymm ?_ (le_inf le_sup_right hp)
  intro x hx
  have h := projects (b.sum.π q) (b.cutoff_ker _) (fun y hy => b.sum.fixes _ y (hp hy)) hx.1
  rwa [b.sum.fixes q x hx.2] at h

theorem Basis.other {q i : ℕ} (hi : i ≠ q) (hp : P ≤ D q) :
    (cutoff D q ⊔ P) ⊓ D i = if i < q then D i else ⊥ := by
  split
  next h =>
    exact inf_eq_right.mpr (le_trans (Finset.le_sup (f := D) (Finset.mem_range.mpr h)) le_sup_left)
  next h =>
    refine bot_unique fun x hx => (Submodule.mem_bot K).mpr ?_
    exact (b.sum.fixes i x hx.2).symm.trans (LinearMap.mem_ker.mp (b.above (by omega) hp hx.1))


variable {l : Label z}

theorem Step.degree (h : Step z (cutoff D) P Q l) :
    Step z (fun _ => ⊥) (P ⊓ D l.1) (Q ⊓ D l.1) l ∧
      ∀ i, i ≠ l.1 → P ⊓ D i = Q ⊓ D i := by
  obtain ⟨_,_,S,hi,rfl,rfl⟩ := h
  have h₁ := le_trans ((z _ _).cut_le S) (b.le _ _)
  have h₂ := le_trans ((z _ _).cut_le (insert l.2.2 S)) (b.le _ _)
  constructor
  · rw [b.current h₁,b.current h₂]
    exact ⟨(z _ _).next hi,appears_cut b z _ _ S _ hi,S,hi,
      (bot_sup_eq _).symm,(bot_sup_eq _).symm⟩
  intro i hi
  rw [b.other hi h₁,b.other hi h₂]

theorem Step.threshold (h : Step z (cutoff D) P Q l) (i : ℕ) (m : ℤ) :
    P ⊓ R i m < Q ⊓ R i m ↔ i = l.1 ∧ l.2.1 ≤ m := by
  constructor
  · intro hlt
    have he : i = l.1 := by
      by_contra hn
      apply hlt.ne
      rw [← inf_eq_right.mpr (b.le i m),← inf_assoc,← inf_assoc,(h.degree b).2 i hn]
    subst i
    refine ⟨rfl,le_of_not_gt fun hm => ?_⟩
    obtain ⟨_,_,S,_,hP,_⟩ := h
    have hp : R l.1 m ≤ P := by
      rw [hP]
      refine le_trans (b.mono _ (show m ≤ l.2.1-1 by omega)) (le_trans ?_ le_sup_right)
      exact le_trans ((z _ _).cut_empty (b.mono _ (by omega))).ge
        ((z _ _).cut_mono (Finset.empty_subset S))
    exact hlt.not_ge (le_inf (le_trans inf_le_right hp) inf_le_right)
  rintro ⟨rfl,hm⟩
  obtain ⟨⟨x,hx,hz,hn⟩,hP⟩ := (h.2.1 l).mpr rfl
  exact lt_of_le_not_ge (inf_le_inf_right _ (Classical.choice h.1).le)
    (fun he => hP ⟨x,(he ⟨hx,b.mono _ hm x.property⟩).1,hz,hn⟩)

end PhaseTwo.GaloisLayer
