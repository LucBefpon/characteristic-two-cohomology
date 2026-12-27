import PhaseTwo.GaloisFiltrationGlobal

/-! # Occurrence exactly once, with a distinguished quotient for every change -/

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
variable {r} {base : ℕ → Submodule K R} {T : Submodule K R} (J : r.Filtration X base T)

theorem Columns.Filtration.appears_step (n : ℕ) (a : r.s.Index) :
    r.Appears (J.stage n) (J.stage (n+1)) a ↔
      r.Step X base (J.stage n) (J.stage (n+1)) a := by
  constructor
  · intro ha
    rcases (J.step n).2.2 with h|⟨c,hc⟩
    · exact (ha.2 (r.seen_mono h.ge ha.1)).elim
    exact ((hc.2.1 a).mp ha).symm ▸ hc
  exact fun h => (h.2.1 a).mpr rfl

theorem Columns.Filtration.next_unique (n : ℕ) (hn : J.stage n ≠ T) :
    ∃! a, r.Step X base (J.stage n) (J.stage (n+1)) a := by
  have hlt := (J.strict n).2.resolve_left hn
  obtain ⟨a,ha⟩ := (J.step n).2.2.resolve_left hlt.ne
  exact ⟨a,ha,fun c hc => (ha.2.1 c).mp ((J.appears_step n c).mpr hc)⟩

theorem Columns.Filtration.at_most_once {i j : ℕ} {a : r.s.Index}
    (hi : r.Step X base (J.stage i) (J.stage (i+1)) a)
    (hj : r.Step X base (J.stage j) (J.stage (j+1)) a) : i = j := by
  have h := (J.appears_step i a).mpr hi
  have k := (J.appears_step j a).mpr hj
  rcases lt_trichotomy i j with e|e|e
  · exact (k.2 (r.seen_mono (J.mono e) h.1)).elim
  · exact e
  exact (h.2 (r.seen_mono (J.mono e) k.1)).elim

theorem Columns.Filtration.occurs (a : r.s.Index) :
    (∃! n, r.Step X base (J.stage n) (J.stage (n+1)) a) ↔ r.Seen T a := by
  constructor
  · rintro ⟨n,hn,_⟩
    exact r.seen_mono (J.le _) ((J.appears_step n a).mpr hn).1
  rintro ⟨x,hx,ht,hn⟩
  obtain ⟨k,hk⟩ := J.exhaustive x.val ht
  have h : r.Seen (J.stage k) a := ⟨x,hx,hk,hn⟩
  clear hk
  induction k with
  | zero =>
    rw [J.zero] at h
    exact (r.unseen a h).elim
  | succ n ih =>
    by_cases he : r.Seen (J.stage n) a
    · exact ih he
    have h' := (J.appears_step n a).mp ⟨h,he⟩
    exact ⟨n,h',fun _ hj => J.at_most_once hj h'⟩

theorem Columns.Filtration.every (J : r.Filtration X base ⊤)
    (a : r.s.Index) : ∃! n, r.Step X base (J.stage n) (J.stage (n+1)) a :=
  (J.occurs a).mpr (r.seen_mono le_top (r.seen_degree a))

include b in
theorem Columns.Filtration.in_degree {q : ℕ} (J : r.Filtration X base (D q)) (a : r.s.Index) :
    (∃! n, r.Step X base (J.stage n) (J.stage (n+1)) a) ↔ r.degree a = q :=
  (J.occurs a).trans (r.seen_degree_iff b a q)

end PhaseTwo.GaloisFiltration
