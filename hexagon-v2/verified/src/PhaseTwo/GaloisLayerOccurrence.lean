import PhaseTwo.GaloisLayerSeen
import PhaseTwo.GaloisFiltrationAppend

/-! # Occurrences in one degree and after appending all lower degrees -/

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
open GroundFiltration

include a in
theorem level_stable (q : ℕ) (m : ℤ) : V.CoeffStable (R q m) := by
  intro u x hx
  rw [← (a q m).pair.act_level u ⟨x,hx⟩]
  exact ((a q m).pair.level.action u ⟨x,hx⟩).property

include b

include a in
theorem degree_stable (q : ℕ) : V.CoeffStable (D q) := by
  intro u x hx
  obtain ⟨m,hm⟩ := b.exhaustive q x hx
  exact b.le q m (level_stable a q m u x hm)

include a in
theorem cutoff_stable (q : ℕ) : V.CoeffStable (cutoff D q) := by
  induction q with
  | zero => rw [cutoff_zero]; exact GaloisFiltration.stable_bot _
  | succ q ih =>
    rw [cutoff_succ]
    exact GaloisFiltration.stable_sup ih (degree_stable b a q)

theorem Basis.cutoff_ker (q : ℕ) : cutoff D q ≤ LinearMap.ker (b.sum.π q) :=
  Finset.sup_le fun i hi => b.sum.lower q i (Finset.mem_range.mp hi)

theorem seen_sup {q : ℕ} (hp : P ≤ D q) (l : Label a) :
    Seen a (cutoff D q ⊔ P) l ↔ l.1 < q ∨ Seen a P l := by
  constructor
  · rintro ⟨x,hp',hz,hn⟩
    have hx := b.le _ _ x.property
    rcases lt_trichotomy l.1 q with h|rfl|h
    · exact Or.inl h
    · have he := projects (b.sum.π l.1) (b.cutoff_ker _) (fun z hz =>
        b.sum.fixes _ z (hp hz)) hp'
      rw [b.sum.fixes _ _ hx] at he
      exact Or.inr ⟨x,he,hz,hn⟩
    have hk : cutoff D q ⊔ P ≤ LinearMap.ker (b.sum.π l.1) :=
      sup_le (Finset.sup_le fun i hi =>
        b.sum.lower _ _ (lt_trans (Finset.mem_range.mp hi) h)) (le_trans hp (b.sum.lower _ _ h))
    have he : x.val = 0 := (b.sum.fixes _ _ hx).symm.trans (LinearMap.mem_ker.mp (hk hp'))
    exact (hn ((project_zero x).mpr (he ▸ Submodule.zero_mem _))).elim
  rintro (h|h)
  · have hle : D l.1 ≤ cutoff D q := Finset.le_sup (f := D) (Finset.mem_range.mpr h)
    exact seen_mono a (le_trans hle le_sup_left) ((seen_degree b a l _).mpr rfl)
  exact seen_mono a le_sup_right h

theorem appears_sup {q : ℕ} (hp : P ≤ Q) (hq : Q ≤ D q) (l : Label a) :
    Appears a (cutoff D q ⊔ P) (cutoff D q ⊔ Q) l ↔ Appears a P Q l := by
  rw [Appears,seen_sup b a hq,seen_sup b a (le_trans hp hq),Appears]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h.resolve_left (fun hd => hn (Or.inl hd)),fun h' => hn (Or.inr h')⟩
  rintro ⟨h,hn⟩
  have hd := (seen_degree b a l q).mp (seen_mono a hq h)
  exact ⟨Or.inr h,fun h' => hn (h'.resolve_left (not_lt_of_ge hd.ge))⟩

end PhaseTwo.GaloisLayer
