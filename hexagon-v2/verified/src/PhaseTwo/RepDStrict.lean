import PhaseTwo.RepDSubalgebra

/-!
# Good filtrations with no repetitions before exhaustion

A finite filtration can be extended by its last term. Conversely any
repeated terms before the last can be deleted, preserving the rational
quotient identifications. This applies also to the filtrations in
Theorem B.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A B : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B}

def StrictToEnd (J : d.GoodFiltration X) : Prop :=
  ∀ n, J.stage n = ⊤ ∨ J.stage n < J.stage (n+1)

theorem next_factor (J : d.GoodFiltration X) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ J.stage n = J.stage m ∧
      (J.stage n = ⊤ ∨ J.stage n < J.stage (m+1)) := by
  classical
  have step (m : ℕ) (hn : n ≤ m)
      (h : ∀ k, n ≤ k → k < m → J.stage k = J.stage (k+1)) : J.stage n = J.stage m := by
    induction m,hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (ih fun k hk hu => h k hk (by omega)).trans (h m hm (by omega))
  by_cases ht : J.stage n = ⊤
  · exact ⟨n,le_rfl,rfl,Or.inl ht⟩
  have h : ∃ m : ℕ, n ≤ m ∧ J.stage m ≠ J.stage (m+1) := by
    by_contra! h
    apply ht
    apply top_unique
    intro b _
    obtain ⟨k,hk⟩ := J.exhaustive b
    rw [step (max n k) (le_max_left _ _) (fun i hi _ => h i hi)]
    exact J.mono (le_max_right _ _) hk
  obtain ⟨hn,hne⟩ := Nat.find_spec h
  have he := step (Nat.find h) hn fun k hk hu => by
    by_contra he
    exact (Nat.find_min h hu) ⟨hk,he⟩
  exact ⟨_,hn,he,Or.inr (he.symm ▸ lt_of_le_of_ne (J.mono (Nat.le_succ _)) hne)⟩

theorem compress_filtration (J : d.GoodFiltration X) :
    ∃ H : d.GoodFiltration X, StrictToEnd H := by
  choose k hk he hs using next_factor J
  let u : ℕ → ℕ := Nat.rec 0 (fun _ n => k n + 1)
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun n => Nat.lt_succ_of_le (hk (u n))
  let W := fun n => J.stage (u n)
  have ha (n) (g : G.Point K) (b : B) (hb : b ∈ W n) : X.act g b ∈ W n :=
    J.stable _ _ _ hb
  refine ⟨⟨W,J.zero,J.mono.comp hu.monotone,?_,ha,?_⟩,fun n => hs (u n)⟩
  · intro b
    obtain ⟨n,hn⟩ := J.exhaustive b
    exact ⟨n,J.mono (hu.id_le n) hn⟩
  intro n
  rcases J.factor (k (u n)) with h | ⟨a,h₁,p,hp,hk',hg⟩
  · exact Or.inl ((he (u n)).trans h)
  exact Or.inr ⟨a,h₁,p,hp,fun x => (hk' x).trans (by
    change x.val ∈ J.stage (k (u n)) ↔ x.val ∈ J.stage (u n)
    rw [he (u n)]),hg⟩

theorem strict_good_iff (sep : G.separating) :
    Nonempty (d.GoodFiltration X) ↔
      ∃ J : d.GoodFiltration X, StrictToEnd J ∧ J.Rational sep := by
  refine ⟨?_,fun ⟨J,_⟩ => ⟨J⟩⟩
  rintro ⟨J⟩
  obtain ⟨H,hH⟩ := compress_filtration J
  exact ⟨H,hH,H.rational sep⟩

end PhaseTwo.Rep
