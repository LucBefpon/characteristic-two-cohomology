import SchemeMarkedOrder
import PhaseTwo.COrderDegree
import PhaseTwo.MultiplicityLocalPair

/-!
# The two orders induced from the ordinary closures

At the vertices, the restriction of the splitting is strict for the
orders measured in the two *ordinary* local rings. This is proved on
functions first. The initial form formula also covers inhomogeneous
elements and zero symbols.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {W : ℕ → Ideal R} [Filtration W] (l : Gr W →ₐ[K] R)
    (hl : ∀ i z, z ∈ grade K W i → ∃ h : l z ∈ W i, term W i (l z) h = z)
include hl

private theorem leading_of_tail (q : ℕ) (z : Gr W) (hz : ∀ i < q, proj W i z = 0) :
    ∃ h : l z ∈ W q, term W q (l z) h = proj W q z := by
  let P (b : Gr W) := ∃ h : l b ∈ W q, term W q (l b) h = proj W q b
  have h0 : P 0 := by
    unfold P
    rw [map_zero, map_zero]
    exact ⟨(W q).zero_mem, term_zero W q _⟩
  have hadd : ∀ a b, P a → P b → P (a+b) := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    unfold P
    rw [map_add, map_add, ← ea, ← eb, term_add]
    exact ⟨_, rfl⟩
  obtain ⟨p, rfl⟩ := grMk_surjective W z
  change P (grMk W p)
  have hs : ∑ i ∈ p.val.support, proj W i (grMk W p) = grMk W p := by
    simp only [proj_grMk, sum_term]
  rw [← hs]
  refine Finset.sum_induction _ P hadd h0 ?_
  intro i _
  by_cases hi : i < q
  · rw [hz i hi]
    exact h0
  obtain ⟨ha, ea⟩ := hl i _ (show proj W i (grMk W p) ∈ grade K W i from ⟨_, rfl⟩)
  unfold P
  refine ⟨Filtration.down (W := W) (le_of_not_gt hi) ha, ?_⟩
  by_cases h : q = i
  · subst i
    rw [ea]
    simp only [proj_grMk, proj_term, ite_true]
  · rw [show proj W q (proj W i (grMk W p)) = 0 by
      rw [proj_grMk, proj_term, ite_eq_right h], term_eq_zero_iff]
    exact Filtration.down (W := W) (by omega : q+1 ≤ i) ha

private theorem lifted_order_iff (q : ℕ) (z : Gr W) :
    l z ∈ W q ↔ ∀ i < q, proj W i z = 0 := by
  induction q with
  | zero => exact ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim, fun _ => mem_zero W _⟩
  | succ q ih =>
    constructor
    · intro h i hi
      have hp := ih.mp (Filtration.down (W := W) (Nat.le_succ q) h)
      by_cases he : i = q
      · subst i
        obtain ⟨ha, ea⟩ := leading_of_tail l hl q z hp
        exact ea.symm.trans ((term_eq_zero_iff W ha).mpr h)
      · exact hp i (by omega)
    · intro h
      obtain ⟨ha, ea⟩ := leading_of_tail l hl q z (fun i hi => h i (by omega))
      exact (term_eq_zero_iff W ha).mp (ea.trans (h _ q.lt_succ_self))
end

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {red : G.Reductive} {x : Null G} {e : lieRing red x ≃ₐ[K] groupRing red x}

omit [CharP K 2] [IsAlgClosed K] in
private theorem incl_proj {R : Type} [CommRing R] [Algebra K R] (I : Ideal R)
    (U : Subalgebra K R) (q : ℕ) (z : Gr (subFilt I U)) :
    proj (adic I) q (grIncl I U z) = grIncl I U (proj _ q z) := by
  induction z using gr_induction _ with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | hom i a ha =>
    erw [grIncl_term, proj_term, proj_term]
    split
    · exact (grIncl_term I U ha).symm
    · exact (map_zero _).symm

private theorem gradedReduction (red : G.Reductive) (x : Null G) :
    Graded (RingHom.ker (tangentMap red x)) := by
  let := coord_domain red x
  let := (tangentMap red x).toRingHom.domain_nontrivial
  let : CharP (tangent red x) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  exact Graded.of_squares (tangentMap_zero red x)

private theorem symbols_proj (red : G.Reductive) (x : Null G)
    (q : ℕ) (z : Gr (orderAtOne red x)) :
    (vertexGrading (tangentMap_surj red x) (gradedReduction red x)).proj q
        (actualSymbols red x z).val =
      (actualSymbols red x (proj (orderAtOne red x) q z)).val := by
  rw [actualSymbols_val, actualSymbols_val, vertex_projection, incl_proj]

private theorem lie_tail (red : G.Reductive) (x : Null G) (q : ℕ) (z : Gr (orderAtOne red x)) :
    (actualSymbols red x z).val ∈ lieVertex red x ^ q ↔
      ∀ i < q, proj (orderAtOne red x) i z = 0 := by
  change _ ∈ adic (vertex (tangentMap red x)) q ↔ _
  rw [vertex_filtration (tangentMap_surj red x) (gradedReduction red x)]
  change (actualSymbols red x z).val ∈
    (vertexGrading (tangentMap_surj red x) (gradedReduction red x)).tail q ↔ _
  constructor
  · intro h i hi
    have hv := h i hi
    rw [symbols_proj] at hv
    exact (map_eq_zero_iff _ (actualSymbols red x).injective).mp (Subtype.ext hv)
  · intro h i hi
    rw [symbols_proj, h i hi, map_zero]
    rfl

private theorem split_lift (he : RestrictedSplitting red x e)
    (q : ℕ) (z : Gr (orderAtOne red x)) (hz : z ∈ grade K (orderAtOne red x) q) :
    ∃ h : e (actualSymbols red x z) ∈ orderAtOne red x q,
      term _ q _ h = z := by
  obtain ⟨h, ha⟩ := he.term q _ ((actualSymbols_degree red x q z).mpr hz)
  exact ⟨h, (actualSymbols red x).injective ha⟩

theorem restricted_strict (he : RestrictedSplitting red x e) (q : ℕ) (b : lieRing red x) :
    e b ∈ orderAtOne red x q ↔ b.val ∈ lieVertex red x ^ q := by
  obtain ⟨z, rfl⟩ := (actualSymbols red x).surjective b
  rw [lie_tail]
  exact lifted_order_iff (e.toAlgHom.comp (actualSymbols red x).toAlgHom) (split_lift he) q z

private theorem lie_symbol_term (red : G.Reductive) (x : Null G)
    (q : ℕ) (b : Coord x.property) (hb : b ∈ lieVertex red x ^ q) :
    lieTangentEquiv red x (term (adic (lieVertex red x)) q b hb) =
      (vertexGrading (tangentMap_surj red x) (gradedReduction red x)).proj q b := by
  change vertexTangent (tangentMap_surj red x) (gradedReduction red x)
    (term (adic (lieVertex red x)) q b hb) = _
  unfold vertexTangent
  rw [AlgEquiv.trans_apply, changeGr_term, NatGrading.grEquiv_term]
  rfl

theorem restricted_initial (he : RestrictedSplitting red x e) (q : ℕ)
    (b : lieRing red x) (hb : b.val ∈ lieVertex red x ^ q) :
    (actualSymbols red x (term _ q (e b) ((restricted_strict he q b).mpr hb))).val =
      lieTangentEquiv red x (term (adic (lieVertex red x)) q b.val hb) := by
  obtain ⟨z, rfl⟩ := (actualSymbols red x).surjective b
  obtain ⟨ha, ea⟩ := leading_of_tail (e.toAlgHom.comp (actualSymbols red x).toAlgHom)
    (split_lift he) q z ((lie_tail red x q z).mp hb)
  rw [lie_symbol_term red x, symbols_proj]
  exact congrArg (fun v => (actualSymbols red x v).val) ea

end
end SchemeMarked

#print axioms SchemeMarked.restricted_strict
#print axioms SchemeMarked.restricted_initial
