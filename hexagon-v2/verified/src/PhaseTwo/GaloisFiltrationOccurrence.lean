import PhaseTwo.GaloisFiltrationSeen

/-! # The unique orbit added at a step, and its behavior across lower degrees -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)
open scoped Classical
open GroundFiltration

def Columns.Appears (P Q : Submodule K R) (a : r.s.Index) : Prop :=
  r.Seen Q a ∧ ¬ r.Seen P a

include b

theorem Columns.appears_cut (S : Finset r.s.Index) (a : r.s.Index) (ha : a ∉ S)
    (c : r.s.Index) :
    r.Appears (r.cut (r.degree a) (r.height a) S)
      (r.cut (r.degree a) (r.height a) (insert a S)) c ↔ c = a := by
  rw [Appears,r.seen_cut b,r.seen_cut b]
  constructor
  · rintro ⟨⟨hd,h|⟨he,hm⟩⟩,hn⟩
    · exact (hn ⟨hd,Or.inl h⟩).elim
    exact (Finset.mem_insert.mp hm).resolve_right fun hc => hn ⟨hd,Or.inr ⟨he,hc⟩⟩
  rintro rfl
  refine ⟨⟨rfl,Or.inr ⟨rfl,Finset.mem_insert_self _ _⟩⟩,?_⟩
  exact fun h => ha ((h.2.resolve_left (lt_irrefl _)).2)

theorem Basis.cutoff_ker (q : ℕ) : cutoff D q ≤ LinearMap.ker (b.sum.π q) :=
  Finset.sup_le fun i hi => b.sum.lower q i (Finset.mem_range.mp hi)

theorem Columns.seen_sup {P : Submodule K R} {q : ℕ} (hp : P ≤ D q) (a : r.s.Index) :
    r.Seen (cutoff D q ⊔ P) a ↔ r.degree a < q ∨ r.Seen P a := by
  constructor
  · rintro ⟨x,hx,hp',hn⟩
    rcases lt_trichotomy (r.degree a) q with h|rfl|h
    · exact Or.inl h
    · have he := projects (b.sum.π (r.degree a)) (b.cutoff_ker _) (fun z hz =>
        b.sum.fixes _ z (hp hz)) hp'
      rw [b.sum.fixes _ _ hx] at he
      exact Or.inr ⟨x,hx,he,hn⟩
    have hk : cutoff D q ⊔ P ≤ LinearMap.ker (b.sum.π (r.degree a)) :=
      sup_le (Finset.sup_le fun i hi =>
        b.sum.lower _ _ (lt_trans (Finset.mem_range.mp hi) h)) (le_trans hp (b.sum.lower _ _ h))
    exact (r.nonzero hn ((b.sum.fixes _ _ hx).symm.trans (LinearMap.mem_ker.mp (hk hp')))).elim
  rintro (h|h)
  · have hle : D (r.degree a) ≤ cutoff D q := Finset.le_sup (f := D) (Finset.mem_range.mpr h)
    exact r.seen_mono (le_trans hle le_sup_left) (r.seen_degree a)
  exact r.seen_mono le_sup_right h

theorem Columns.appears_sup {P Q : Submodule K R} {q : ℕ} (hp : P ≤ Q) (hq : Q ≤ D q)
    (a : r.s.Index) :
    r.Appears (cutoff D q ⊔ P) (cutoff D q ⊔ Q) a ↔ r.Appears P Q a := by
  rw [Appears,r.seen_sup b hq,r.seen_sup b (le_trans hp hq),Appears]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h.resolve_left (fun hd => hn (Or.inl hd)),fun h' => hn (Or.inr h')⟩
  rintro ⟨h,hn⟩
  have hd := (r.seen_degree_iff b a q).mp (r.seen_mono hq h)
  exact ⟨Or.inr h,fun h' => hn (h'.resolve_left (not_lt_of_ge hd.ge))⟩

end PhaseTwo.GaloisFiltration
