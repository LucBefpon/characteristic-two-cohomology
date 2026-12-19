import CharTwo.VertexFree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Comparing graded bases using finite sets of words

If two homogeneous families have the same finite number of terms up to
each degree, spanning implies independence for one family as soon as
the other is a basis. Conversely, independence up to a given degree
already gives spanning through that degree.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Regular Free Module
set_option autoImplicit false

variable {I σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {f : I → ℕ} {d N : ℕ} {w : B → ℕ}

/-- The terms whose weights are at most N. -/
abbrev Slice (f : I → ℕ) (N : ℕ) := {i : I // f i ≤ N}

theorem finite_slice [Fintype σ] [Fintype B] (hd : 0 < d)
    (w : B → ℕ) (N : ℕ) : Finite (Slice (weight (σ := σ) d w) N) := by
  let J := Slice (weight (σ := σ) d w) N
  have bound (k : J) (i : σ) : k.val.2 i < N+1 := by
    have h := k.property
    rw [weight] at h
    have := Finsupp.le_degree i k.val.2
    have := Nat.le_mul_of_pos_left (Finsupp.degree k.val.2) hd
    omega
  let e : J → B × (σ → Fin (N+1)) := fun k => (k.val.1,fun i => ⟨k.val.2 i,bound k i⟩)
  refine Finite.of_injective e ?_
  intro k l h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun t : B × (σ → Fin (N+1)) => t.1) h
  exact Finsupp.ext fun i => congrArg Fin.val (congrFun (congrArg Prod.snd h) i)

/-- Span of all members of a family up to a given weight. -/
def space (K : Type) [Field K] [Algebra K R] (f : I → ℕ) (N : ℕ) (v : I → R) :
    Submodule K R :=
  Submodule.span K (Set.range (v ∘ (Subtype.val : Slice f N → I)))

theorem space_subset (K : Type) [Field K] [Algebra K R] (f : I → ℕ) (N : ℕ)
    (v : I → R) : space K f N v ≤ Submodule.span K (Set.range v) := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,rfl⟩

variable (G : Grading (algebraMap K R) H) {u v : I → R}

include G in
theorem pure_mem_space (hv : ∀ i, H (f i) (v i))
    (hs : Submodule.span K (Set.range v) = ⊤) {x : R} {q : ℤ}
    (hx : H q x) (hq : q ≤ N) : x ∈ space K f N v := by
  have h : x ∈ Submodule.span K (Set.range v) := by rw [hs];trivial
  rw [← G.fixed hx]
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [G.on_pure (hv i)]
    split
    · exact Submodule.subset_span ⟨(⟨i,by omega⟩ : Slice f N),rfl⟩
    exact Submodule.zero_mem _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a y _ hy => rw [G.smul];exact Submodule.smul_mem _ a hy

include G in
theorem space_le (hu : ∀ i, H (f i) (u i)) (hv : ∀ i, H (f i) (v i))
    (hs : Submodule.span K (Set.range v) = ⊤) : space K f N u ≤ space K f N v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact pure_mem_space G hv hs (hu i.val) (by exact_mod_cast i.property)

include G in
theorem space_eq [Finite (Slice f N)] (hu : ∀ i, H (f i) (u i))
    (hv : ∀ i, H (f i) (v i)) (hs : Submodule.span K (Set.range v) = ⊤)
    (hi : LinearIndependent K v)
    (hj : LinearIndependent K (u ∘ (Subtype.val : Slice f N → I))) :
    space K f N u = space K f N v := by
  let := Fintype.ofFinite (Slice f N)
  have hi' := hi.comp (Subtype.val : Slice f N → I) Subtype.val_injective
  let : Module.Finite K (space K f N v) := Module.Finite.span_of_finite _ (Set.finite_range _)
  exact Submodule.eq_of_le_of_finrank_eq (space_le G hu hv hs)
    ((finrank_span_eq_card hj).trans (finrank_span_eq_card hi').symm)

theorem independent_of_rank [Fintype I]
    (h : finrank K (Submodule.span K (Set.range v)) = Fintype.card I) :
    LinearIndependent K v := by
  let L := Finsupp.linearCombination K v
  have he : L.range = Submodule.span K (Set.range v) := Finsupp.range_linearCombination K
  let : Module.Finite K L.range := by
    rw [he]
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  have hd : finrank K (I →₀ K) = finrank K L.range := by
    rw [he,h,finrank_finsupp,finrank_self,mul_one]
  have hs : Function.Surjective L.rangeRestrict := by
    rintro ⟨x,y,hy⟩
    exact ⟨y,Subtype.ext hy⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact fun _ _ h => hi (Subtype.ext h)

include G in
theorem independent_of_spanning (hfin : ∀ N, Finite (Slice f N))
    (hu : ∀ i, H (f i) (u i)) (hv : ∀ i, H (f i) (v i))
    (hs : Submodule.span K (Set.range v) = ⊤) (hi : LinearIndependent K v)
    (ht : Submodule.span K (Set.range u) = ⊤) : LinearIndependent K u := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro S
  let N := S.sup f
  let : Fintype (Slice f N) := @Fintype.ofFinite _ (hfin N)
  have he : space K f N u = space K f N v :=
    le_antisymm (space_le G hu hv hs) (space_le G hv hu ht)
  have hd : finrank K (space K f N u) = Fintype.card (Slice f N) := by
    rw [he]
    exact finrank_span_eq_card (hi.comp (Subtype.val : Slice f N → I) Subtype.val_injective)
  let e : ↥S → Slice f N := fun i => ⟨i.val,Finset.le_sup (f := f) i.property⟩
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (Subtype.val : Slice f N → I) h)
  exact (independent_of_rank (v := u ∘ (Subtype.val : Slice f N → I)) hd).comp e hinj

end CharTwo.Vertex.Transfer
