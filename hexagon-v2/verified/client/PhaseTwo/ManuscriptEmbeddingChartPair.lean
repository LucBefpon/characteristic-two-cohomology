import PhaseTwo.ManuscriptEmbeddingChartOrbit

/-!
# A pair of spaces with products in the invariant bound
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

/-- The linear system is saturated for multiplication by the second
space. Thus every translated section can be tested on the old system. -/
structure Pair (T : Subalgebra K E) (L M N : Submodule K E) (b : E) : Prop where
  one : (1 : E) ∈ M
  mem : b ∈ N
  nz : b ≠ 0
  products : ∀ x ∈ M, ∀ y ∈ N, x*y ∈ L
  regular : M ≤ T.toSubmodule
  full : ∀ x ∈ T, (∀ y ∈ N, x*y ∈ L) → x ∈ M
  generates : T ≤ Algebra.adjoin K (M : Set E)

theorem Pair.fg (h : Pair T L M N b) (hf : L.FG) : M.FG := by
  let := Module.Finite.iff_fg.mpr hf
  let f := (LinearMap.mul K E b).comp M.subtype
  have hl (x : M) : f x ∈ L := by
    change b * x.val ∈ L
    rw [mul_comm]
    exact h.products _ x.property _ h.mem
  refine Module.Finite.iff_fg.mp (Module.Finite.of_injective (f.codRestrict L hl) ?_)
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ h.nz (congrArg Subtype.val he))

def dual (s : Set E) (L : Submodule K E) : Submodule K E where
  carrier := {y | ∀ x ∈ s, x*y ∈ L}
  add_mem' := fun ha hb x hx => by rw [mul_add]; exact L.add_mem (ha _ hx) (hb _ hx)
  zero_mem' := fun _ _ => by rw [mul_zero];exact L.zero_mem
  smul_mem' := fun r _ h x hx => by rw [mul_smul_comm];exact L.smul_mem r (h _ hx)

theorem pair_of_bound {s : Set E} (hs : s ⊆ T) (hg : T ≤ Algebra.adjoin K s) (h1 : 1 ∈ s)
    (hb : b ≠ 0) (h : ∀ x ∈ s, x*b ∈ L) :
    ∃ M N, Pair T L M N b := by
  let N := dual s L
  let M := T.toSubmodule ⊓ dual (N : Set E) L
  have hM : s ⊆ M := fun x hx => ⟨hs hx,fun y hy => by rw [mul_comm];exact hy x hx⟩
  refine ⟨M,N,hM h1,h,hb,?_,inf_le_left,?_,hg.trans (Algebra.adjoin_mono hM)⟩
  · intro x hx y hy
    rw [mul_comm]
    exact hx.2 y hy
  exact fun x hx he => ⟨hx,fun y hy => by rw [mul_comm];exact he y hy⟩

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

theorem pair_exists [IsDomain R] [CharP K 2] [IsAlgClosed K] [IsIntegrallyClosed R]
    [Algebra.FiniteType K R] (X : G.AlgebraAction R)
    (T : Subalgebra K E) [IsFractionRing T E] [Algebra.FiniteType K T] :
    ∃ L M N b, Envelope X L ∧ Pair T L M N b := by
  obtain ⟨s,hs⟩ := (Subalgebra.fg_iff_finiteType T).mpr inferInstance
  let t := insert 1 s
  have ht : (t : Set E) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact T.one_mem
    · rw [←hs]
      exact Algebra.subset_adjoin hx
  have hg : T ≤ Algebra.adjoin K (t : Set E) := by
    rw [←hs]
    exact Algebra.adjoin_mono fun _ h => Finset.mem_insert_of_mem h
  obtain ⟨L,b,hL,hb,h⟩ := orbit_envelope X T t
  obtain ⟨M,N,hP⟩ := pair_of_bound ht hg (Finset.mem_insert_self ..) hb h
  exact ⟨L,M,N,b,hL,hP⟩

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
