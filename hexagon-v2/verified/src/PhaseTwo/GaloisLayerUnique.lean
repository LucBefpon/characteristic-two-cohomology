import PhaseTwo.GaloisLayerGlobal

/-! # Nonzero summands appear exactly once in each appropriate filtration -/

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
variable {z} {base : ℕ → Submodule K M} (J : Filtration z base T)

theorem Filtration.appears_step (n : ℕ) (a : Label z) :
    Appears z (J.stage n) (J.stage (n+1)) a ↔
      Step z base (J.stage n) (J.stage (n+1)) a := by
  constructor
  · intro ha
    rcases (J.step n).2.2 with h|⟨c,hc⟩
    · exact (ha.2 (seen_mono z h.ge ha.1)).elim
    exact ((hc.2.1 a).mp ha).symm ▸ hc
  exact fun h => (h.2.1 a).mpr rfl

theorem Filtration.next_unique (n : ℕ) (hn : J.stage n ≠ T) :
    ∃! a, Step z base (J.stage n) (J.stage (n+1)) a := by
  have hlt := (J.strict n).2.resolve_left hn
  obtain ⟨a,ha⟩ := (J.step n).2.2.resolve_left hlt.ne
  exact ⟨a,ha,fun c hc => (ha.2.1 c).mp ((J.appears_step n c).mpr hc)⟩

theorem Filtration.at_most_once {i j : ℕ} {a : Label z}
    (hi : Step z base (J.stage i) (J.stage (i+1)) a)
    (hj : Step z base (J.stage j) (J.stage (j+1)) a) : i = j := by
  have h := (J.appears_step i a).mpr hi
  have k := (J.appears_step j a).mpr hj
  rcases lt_trichotomy i j with e|e|e
  · exact (k.2 (seen_mono z (J.mono e) h.1)).elim
  · exact e
  exact (h.2 (seen_mono z (J.mono e) k.1)).elim

theorem Filtration.occurs (a : Label z) :
    (∃! n, Step z base (J.stage n) (J.stage (n+1)) a) ↔ Seen z T a := by
  constructor
  · rintro ⟨n,hn,_⟩
    exact seen_mono z (J.le _) ((J.appears_step n a).mpr hn).1
  rintro ⟨x,ht,hx,hn⟩
  obtain ⟨k,hk⟩ := J.exhaustive x.val ht
  have h : Seen z (J.stage k) a := ⟨x,hk,hx,hn⟩
  clear hk
  induction k with
  | zero =>
    rw [J.zero] at h
    exact (unseen z a h).elim
  | succ n ih =>
    by_cases he : Seen z (J.stage n) a
    · exact ih he
    have h' := (J.appears_step n a).mp ⟨h,he⟩
    exact ⟨n,h',fun _ hj => J.at_most_once hj h'⟩

include b in
theorem Filtration.every (J : Filtration z base T)
    (a : Label z) : ∃! n, Step z base (J.stage n) (J.stage (n+1)) a :=
  (J.occurs a).mpr (seen_mono z (b.sum.le _) ((seen_degree b z a _).mpr rfl))

include b in
theorem Filtration.in_degree {q : ℕ} (J : Filtration z base (D q)) (a : Label z) :
    (∃! n, Step z base (J.stage n) (J.stage (n+1)) a) ↔ a.1 = q :=
  (J.occurs a).trans (seen_degree b z a q)

end PhaseTwo.GaloisLayer
