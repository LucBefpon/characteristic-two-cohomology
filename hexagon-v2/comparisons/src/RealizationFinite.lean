import RealizationDescent
import RealizationReflect

/-! # Finite dimensionality from reflection of the occurring weights

The two-sided height bound is proved on the actual character lattice.
It allows many simultaneous highest weights and arbitrary central parts.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Type} {L : Type} [Field L]
  {μ : J → F.P} {a : F.P}

theorem Occurs.cascade [CharZero L] (hs : d.RootSupport) (hd : d.NoDouble)
    (hm : ∀ k, d.Dominant (μ k)) (ha : Occurs d μ L a) : Occurs d μ L (d.cascadeAction a) := by
  let S : Submonoid (Module.End ℤ F.P) :=
    { carrier := {f | ∀ b, Occurs d μ L b → Occurs d μ L (f b)}
      one_mem' := fun _ h => h
      mul_mem' := fun hf hg b hb => hf _ (hg b hb) }
  exact (show ∀ b, Occurs d μ L b → Occurs d μ L (d.cascadeAction b) from
    cascade_mem hs hd S (fun i _ h => Occurs.reflect hs hm i h)) _ ha

theorem word_height (hs : d.RootSupport) (hd : d.NoDouble) (k : J) (w : List (Node d)) :
    d.height (wt μ k w) = d.height (μ k) - 2 * w.length := by
  induction w with
  | nil => rw [wt,List.length_nil,Nat.cast_zero,mul_zero,sub_zero]
  | cons i w ih =>
    rw [wt,height,sub_pair]
    change d.height (wt μ k w) - d.height i.val = _
    rw [ih,hs.height_simple hd i.property,List.length_cons,Nat.cast_succ]
    omega

variable [Fintype J]

omit [Infinite K] in
theorem boundedMonomials (d : F.Data) (μ : J → F.P) (L : Type) [Field L] (n : ℕ) :
    ∃ S : Set (Words d J L), S.Finite ∧ ∀ k w, List.length w ≤ n → monomial μ k w ∈ S := by
  let T := Set.range (seed (d := d) (L := L) (J := J))
  have ht : T.Finite := Set.finite_range _
  induction n with
  | zero =>
    refine ⟨T,ht,fun k w hw => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)]
    exact ⟨k,rfl⟩
  | succ n ih =>
    obtain ⟨S,hs,h⟩ := ih
    refine ⟨T ∪ ⋃ i : Node d, (down μ i) '' S,ht.union
      (Set.finite_iUnion (fun i => hs.image (down μ i))),fun k w hw => ?_⟩
    cases w with
    | nil => exact Or.inl ⟨k,rfl⟩
    | cons i w =>
      rw [List.length_cons] at hw
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,_,h k w (by omega),rfl⟩)

variable [CharZero L]

theorem monomial_length (hs : d.RootSupport) (hd : d.NoDouble) (hm : ∀ k, d.Dominant (μ k))
    {k : J} {w : List (Node d)} (hn : monomial (L := L) μ k w ≠ 0) :
    w.length ≤ (∑ j : J, |d.height (μ j)|).toNat := by
  have h : Occurs d μ L (wt μ k w) := ⟨_,monomial_mem _ _ _,monomial_graded _ _ _,hn⟩
  obtain ⟨x,_,hx,hne⟩ := h.cascade hs hd hm
  obtain ⟨j,u,hju⟩ : ∃ j u, x j u ≠ 0 := by
    by_contra! he
    exact hne (funext fun l => funext (he l))
  have he := congrArg d.height (hx.support hju)
  rw [hs.signed.height,word_height hs hd,word_height hs hd] at he
  have ht (p : J) : d.height (μ p) ≤ ∑ j : J, |d.height (μ j)| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |d.height (μ j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ p))
  have := ht j
  have := ht k
  omega

theorem cyclicFinite (L : Type) [Field L] [CharZero L] (hs : d.RootSupport) (hd : d.NoDouble)
    (hm : ∀ k, d.Dominant (μ k)) : Module.Finite L (cyclic d μ L) := by
  obtain ⟨S,hS,h⟩ := boundedMonomials d μ L (∑ j : J, |d.height (μ j)|).toNat
  apply Module.Finite.span_of_finite
  refine (hS.insert 0).subset ?_
  rintro _ ⟨⟨k,w⟩,rfl⟩
  by_cases he : monomial (L := L) μ k w = 0
  · exact Or.inl he
  exact Or.inr (h k w (monomial_length hs hd hm he))

#print axioms Occurs.cascade
#print axioms monomial_length
#print axioms cyclicFinite
end PhaseTwo.Manuscript.Forms.Construction
