import EveSpinShort

/-! Assemble the normalized representatives on the moving root system.
A block list has each root exactly once. The actual order in the release
is then recovered using CascadeParameters.product. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity
variable [IsAlgClosed K] {a : J.P} {u : Fin n → J.P} {i j : Index n alt}

theorem Slots.list_product (h : Slots π J.T o u) (h₂ : Axes u)
    (p : d.CascadeParameters) (hv : ∀ t : d.cascade, Blade u o t.val (project π (p.E t)))
    {l : List (Fin n)} (hl : l.Pairwise (· < ·))
    (he : alt = true → Even l.length) (hc : rootsOfBlocks u l ⊆ d.cascade) :
    ∃ s : List d.cascade, s.Nodup ∧ (∀ a, a ∈ s ↔ a.val ∈ rootsOfBlocks u l) ∧
      ∀ k b, (R π (s.map fun a => (p.root a).n).prod).mulVec (slot K alt k b) =
        slot K alt k (if k ∈ l then !b else b) := by
  induction l using List.twoStepInduction with
  | nil =>
    refine ⟨[],List.nodup_nil,by simp [rootsOfBlocks],fun k b => ?_⟩
    simp only [List.map_nil,List.prod_nil,R_one,Matrix.one_mulVec,List.not_mem_nil,ite_false]
  | singleton i =>
    have hi : u i ∈ d.cascade := hc (by simp [rootsOfBlocks])
    let a : d.cascade := ⟨u i,hi⟩
    refine ⟨[a],List.nodup_singleton _,?_,fun k b => ?_⟩
    · intro t
      simp [rootsOfBlocks,a,Subtype.ext_iff]
    rw [List.map_singleton,List.prod_singleton]
    simpa only [List.mem_singleton] using h.short_switch h₂ (single_odd he) (i := i) (p.root a)
      (d.recursion.subset hi) (hv a) k b
  | cons_cons i j l ih _ =>
    obtain ⟨hlt,hl'⟩ := List.pairwise_cons.mp hl
    have ij := hlt j (.head _)
    obtain ⟨hlj,hll⟩ := List.pairwise_cons.mp hl'
    obtain ⟨h₁,h₂'⟩ := rootsOfBlocks_step h₂ hl
    rw [rootsOfBlocks] at hc ⊢
    have ha : u i + u j ∈ d.cascade := hc (Finset.mem_insert_self _ _)
    have hb : u i - u j ∈ d.cascade := hc (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    let a : d.cascade := ⟨u i + u j,ha⟩
    let b : d.cascade := ⟨u i - u j,hb⟩
    obtain ⟨s,hs,hm,hp⟩ := ih hll (tail_even he) (fun _ ht =>
      hc (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)))
    refine ⟨a::b::s,?_,?_,fun k c => ?_⟩
    · rw [List.nodup_cons,List.nodup_cons,List.mem_cons,hm,hm]
      refine ⟨?_,h₂',hs⟩
      rintro (hab|has)
      · exact h₁ (Finset.mem_insert.mpr (.inl (congrArg Subtype.val hab)))
      exact h₁ (Finset.mem_insert_of_mem has)
    · intro t
      simp only [List.mem_cons,hm,Finset.mem_insert,Subtype.ext_iff,a,b]
    have H := h.pair_switch h₂ ij (p.root a) (p.root b)
      (d.recursion.subset ha) (d.recursion.subset hb) (hv a) (hv b)
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc,
      R_mul,← Matrix.mulVec_mulVec,hp,H]
    simp only [List.mem_cons]
    by_cases hk : k ∈ l
    · have hk₁ := (hlt k (.tail _ hk)).ne'
      have hk₂ := (hlj k hk).ne'
      rw [ite_eq_right (not_or.mpr ⟨hk₁,hk₂⟩),ite_eq_left hk,
        ite_eq_left (Or.inr (Or.inr hk))]
    rw [ite_eq_right hk]
    simp only [hk,or_false]

variable [Algebra.FiniteType K A]

theorem Slots.normalized_product (h : Slots π J.T o u) (h₂ : Axes u) (red : G.Reductive)
    (p : d.CascadeParameters) (hv : ∀ t : d.cascade, Blade u o t.val (project π (p.E t)))
    (hc : d.cascade = rootsOfBlocks u (indices n r))
    (hr : r ≤ n) (he : alt = true → Even r) : Swaps r (R π p.n) := by
  obtain ⟨s,hs,hm,hp⟩ := h.list_product h₂ p hv (indices_lt n r)
    (by rw [indices_length hr]; exact he) hc.ge
  have hall (a : d.cascade) : a ∈ s := (hm a).mpr (hc ▸ a.property)
  rw [p.product red s hs hall] at hp
  intro k b
  simp only [hp,indices_mem,turn]

#print axioms Slots.list_product
#print axioms Slots.normalized_product
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
