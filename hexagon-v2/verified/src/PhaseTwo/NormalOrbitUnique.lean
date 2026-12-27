import PhaseTwo.NormalOrbitFiltration

/-! # Each orbit occurs exactly once -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B}
open HeightField HeightKernel Isotypic

variable (p : ∀ m, Pieces red X m)
    {P Q : Submodule K B}

variable {p} (J : Filtration p)

theorem Filtration.appears_step (n : ℕ) (a : Label p) :
    Appears p (J.stage n) (J.stage (n+1)) a ↔ Step p (J.stage n) (J.stage (n+1)) a := by
  constructor
  · intro ha
    rcases (J.step n).2.2 with h|⟨c,hc⟩
    · exact (ha.2 (seen_mono p h.ge ha.1)).elim
    exact ((hc.2.1 a).mp ha).symm ▸ hc
  exact fun h => (h.2.1 a).mpr rfl

theorem Filtration.next_unique (n : ℕ) (hn : J.stage n ≠ ⊤) :
    ∃! a, Step p (J.stage n) (J.stage (n+1)) a := by
  have hlt := (J.strict n).2.resolve_left hn
  obtain ⟨a,ha⟩ := (J.step n).2.2.resolve_left hlt.ne
  exact ⟨a,ha,fun c hc => (ha.2.1 c).mp ((J.appears_step n c).mpr hc)⟩

theorem Filtration.at_most_once {i j : ℕ} {a : Label p}
    (hi : Step p (J.stage i) (J.stage (i+1)) a)
    (hj : Step p (J.stage j) (J.stage (j+1)) a) : i = j := by
  have h := (J.appears_step i a).mpr hi
  have k := (J.appears_step j a).mpr hj
  rcases lt_trichotomy i j with e|e|e
  · exact (k.2 (seen_mono p (J.mono e) h.1)).elim
  · exact e
  exact (h.2 (seen_mono p (J.mono e) k.1)).elim

theorem Filtration.every (a : Label p) : ∃! n, Step p (J.stage n) (J.stage (n+1)) a := by
  obtain ⟨x,_,hx,hn⟩ := seen_level p a
  obtain ⟨k,hk⟩ := J.exhaustive x.val
  have h : Seen p (J.stage k) a := ⟨x,hk,hx,hn⟩
  clear hk
  induction k with
  | zero =>
    rw [J.zero] at h
    exact (unseen p a h).elim
  | succ n ih =>
    by_cases he : Seen p (J.stage n) a
    · exact ih he
    have h' := (J.appears_step n a).mp ⟨h,he⟩
    exact ⟨n,h',fun _ hj => J.at_most_once hj h'⟩

end PhaseTwo.NormalOrbit
