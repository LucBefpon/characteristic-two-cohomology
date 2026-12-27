import PhaseTwo.ManuscriptEarlyHullCompact

/-! # Finite-dimensional approximations with prescribed highest spaces -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

/-- Bound the top values throughout the orbit, keeping them in P. -/
def envelope (d : F.Data) (V : G.Representation M) (m : ℤ) (S P : Submodule K M) :
    Submodule K M where
  carrier := {x | x ∈ S ∧ x ∈ d.W V m ∧ ∀ i : Label d m, ∀ g, value d V i.val g x ∈ P}
  zero_mem' := ⟨S.zero_mem,Submodule.zero_mem _,fun _ _ => by rw [map_zero]; exact P.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,h,h'⟩ ⟨hy,k,k'⟩
    refine ⟨S.add_mem hx hy,Submodule.add_mem _ h k,fun i g => ?_⟩
    rw [map_add]
    exact P.add_mem (h' i g) (k' i g)
  smul_mem' := by
    rintro c x ⟨hx,h,h'⟩
    refine ⟨S.smul_mem _ hx,Submodule.smul_mem _ _ h,fun i g => ?_⟩
    rw [map_smul]
    exact P.smul_mem _ (h' i g)

theorem envelope_stable (hs : Weights.Stable V.onPoints S) (d : F.Data)
    (m : ℤ) (P : Submodule K M) :
    Weights.Stable V.onPoints (envelope d V m S P) := by
  intro g x hx
  refine ⟨hs g _ hx.1,(d.split V).level_stable _ g _ hx.2.1,fun i t => ?_⟩
  rw [value_act]
  exact hx.2.2 i _

theorem envelope_lifts (h : Full d V S) (hl : P ≤ S) (m : ℤ) :
    Lifts d V m P (envelope d V m S P) := by
  intro i v hv hh f
  obtain ⟨x,hx,h'⟩ := h m i v (hl hv) hh f
  refine ⟨x,⟨hx,h'.1,fun j g => ?_⟩,h'⟩
  rw [h'.2]
  split
  · exact P.smul_mem _ hv
  exact P.zero_mem

/-- Join the finite family of top lifts to the full approximation
one height lower. No new highest vectors occur at the top. -/
theorem join_full (hq : Q ≤ envelope d V m S P) (hl : Lifts d V m P Q)
    (hu : U ≤ d.W V (m-1)) (hi : Q ⊓ d.W V (m-1) ≤ U) (h : Full d V U) :
    Full d V (Q ⊔ U) := by
  intro n i v hv hh f
  by_cases hv0 : v = 0
  · subst v
    exact ⟨0,Submodule.zero_mem _,single_zero _ _ _⟩
  have ht : Q ⊔ U ≤ d.W V m := sup_le (fun _ hx => (hq hx).2.1)
    (hu.trans (d.W_mono V (by omega)))
  have hn := d.W_weight V (ht hv) hh.2 hv0
  rw [i.property] at hn
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hv
  rcases hn.eq_or_lt with heq | hlt
  · subst n
    have hp : v ∈ P := by
      rw [← value_one hh.2,← he,map_add,value_prev (hu hy) i 1,add_zero]
      exact (hq hx).2.2 i 1
    obtain ⟨z,hz,h'⟩ := hl i v hp hh f
    exact ⟨z,(show Q ≤ Q ⊔ U from le_sup_left) hz,h'⟩
  have hv' := d.W_mono V (show d.height i.val ≤ m-1 by rw [i.property]; omega) hh.1.2
  have hx' : x ∈ d.W V (m-1) := by
    rw [← he] at hv'
    exact (Submodule.add_mem_iff_left _ (hu hy)).mp hv'
  have hu' : v ∈ U := he ▸ U.add_mem (hi ⟨hx,hx'⟩) hy
  obtain ⟨z,hz,h'⟩ := h n i v hu' hh f
  exact ⟨z,(show U ≤ Q ⊔ U from le_sup_right) hz,h'⟩

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

/-- Every finite stable subspace is contained in a finite full subspace,
without exceeding the height bound or enlarging the ambient module. -/
theorem approximate_bounded (hs : Weights.Stable V.onPoints S) (h : Full d V S) (n : ℕ) :
    ∀ m : ℤ, m < n → ∀ P, Small V S P → P ≤ d.W V m →
      ∃ T, Small V S T ∧ P ≤ T ∧ T ≤ d.W V m ∧ Full d V T := by
  induction n with
  | zero =>
    intro m hm P _ ht
    rw [negative red d V (show m < 0 by omega)] at ht
    exact ⟨⊥,small_bot _ _,ht,bot_le,full_bot _ _⟩
  | succ n ih =>
    intro m hm P hp ht
    let E := envelope d V m S P
    have hp' : Small V E P := ⟨fun x hx => ⟨hp.1 hx,ht hx,fun i g =>
      value_mem hp.2.2 hx _ _⟩,hp.2⟩
    let _ := hp.2.1
    obtain ⟨B,hb,hb'⟩ := small_lifts red (envelope_stable hs d m P)
      (envelope_lifts h hp.1 m) hp.2.2 ht
    let Q := P ⊔ B
    have hq : Small V E Q := small_sup hp' hb
    have hq' : Small V S Q := ⟨fun _ hx => (hq.1 hx).1,hq.2⟩
    have hl : Lifts d V m P Q := by
      intro i v hv hh f
      obtain ⟨x,hx,h'⟩ := hb' i v hv hh f
      exact ⟨x,(show B ≤ Q from le_sup_right) hx,h'⟩
    let _ := hq.2.1
    have hi : Small V S (Q ⊓ d.W V (m-1)) :=
      ⟨inf_le_of_left_le hq'.1,finite_of_le (show Q ⊓ d.W V (m-1) ≤ Q from inf_le_left),
        fun g x hx => ⟨hq.2.2 g _ hx.1,(d.split V).level_stable _ g _ hx.2⟩⟩
    obtain ⟨U,hu,hu',hu'',hf⟩ := ih (m-1) (by omega) _ hi inf_le_right
    exact ⟨Q ⊔ U,small_sup hq' hu,le_sup_of_le_left le_sup_left,
      sup_le (fun _ hx => (hq.1 hx).2.1) (hu''.trans (d.W_mono V (by omega))),
      join_full hq.1 hl hu'' hu' hf⟩

theorem approximate (hs : Weights.Stable V.onPoints S) (h : Full d V S)
    (hp : Small V S P) : ∃ T, Small V S T ∧ P ≤ T ∧ Full d V T := by
  by_cases hn : P = ⊥
  · exact ⟨⊥,small_bot _ _,hn.le,full_bot _ _⟩
  let _ := hp.2.1
  let q := d.orderSectionData red
  obtain ⟨a,ha,_⟩ := LeviCheck.top_weight d V P hp.2.2 hn
    ((q.parameters.contracts q.positive).rational V).1
  obtain ⟨T,ht,hl,_,hf⟩ := approximate_bounded red hs h ((d.height a).toNat+1)
    (d.height a) (by omega) P hp ha
  exact ⟨T,ht,hl,hf⟩

end
end PhaseTwo.Manuscript.Hull
