import CharTwo.VertexBaer

/-!
# Injectivity of the finite-support part of a split family

Every element is reconstructed on a sufficiently large finite set.
In Baer's criterion it suffices to choose such a set simultaneously
for finitely many ideal generators.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.Bar CharTwo.Vertex.Injective
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {R : Type} [CommRing R]

variable {M E ι : Type} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (up : ι → M →ₗ[R] E) (down : ι → E →ₗ[R] M)

def small : Submodule R E := ⨆ i, (up i).range

theorem up_mem (i : ι) (m : M) : up i m ∈ small up :=
  (le_iSup (fun j => (up j).range) i) ⟨m,rfl⟩

variable [DecidableEq ι] (hd : ∀ i j m, down i (up j m) = if i = j then m else 0)

include hd in
theorem small_bounded {x : E} (hx : x ∈ small up) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → ∑ i ∈ t, up i (down i x) = x := by
  refine Submodule.iSup_induction (fun j => (up j).range)
    (motive := fun y => ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      ∑ i ∈ t, up i (down i y) = y) hx ?_ ⟨∅,fun _ _ => by simp⟩ ?_
  · rintro j _ ⟨m,rfl⟩
    refine ⟨{j},fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem j (ht (Finset.mem_singleton_self _))]
    · rw [hd,ite_eq_left rfl]
    intro i _ h
    rw [hd,ite_eq_right h,map_zero]
  rintro x y ⟨s,hs⟩ ⟨r,hr⟩
  refine ⟨s ∪ r,fun t ht => ?_⟩
  simp only [map_add,Finset.sum_add_distrib,hs t (Finset.subset_union_left.trans ht),
    hr t (Finset.subset_union_right.trans ht)]

include hd in
theorem small_iff {x : E} : x ∈ small up ↔
    ∃ s : Finset ι, ∑ i ∈ s, up i (down i x) = x := by
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := small_bounded up down hd hx
    exact ⟨s,hs s le_rfl⟩
  rintro ⟨s,hs⟩
  rw [← hs]
  exact (small up).sum_mem fun i _ => up_mem up i _

include hd in
theorem finite_support_injective [IsNoetherianRing R] (hm : IsInjectiveModule R M) :
    IsInjectiveModule R (small up) := by
  classical
  apply baer_iff.mp
  intro I f
  let : Module.Finite R I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := R) (M := I)
  let F := (small up).subtype.comp f
  choose m hm' using fun i => baer_iff.mpr hm I ((down i).comp F)
  choose t ht using fun x : I => small_bounded up down hd (f x).property
  let S := s.biUnion t
  let y := ∑ i ∈ S, up i (m i)
  have hy : y ∈ small up := (small up).sum_mem fun i _ => up_mem up i _
  let H := (LinearMap.toSpanSingleton R E y).comp I.subtype
  have ker : Submodule.span R (s : Set I) ≤ LinearMap.ker (F-H) := by
    apply Submodule.span_le.mpr
    intro x hx
    change F x - H x = 0
    rw [sub_eq_zero]
    change F x = x.val • ∑ i ∈ S, up i (m i)
    have hx' : t x ⊆ S := fun i hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
    refine (ht x S hx').symm.trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    exact congrArg (up i) (hm' i x)
  rw [hs] at ker
  refine ⟨⟨y,hy⟩,fun x => Subtype.ext ?_⟩
  exact sub_eq_zero.mp (show F x - H x = 0 from ker (Submodule.mem_top (x := x)))

end PhaseTwo.CanonicalField
