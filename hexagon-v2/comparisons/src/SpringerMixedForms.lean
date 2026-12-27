import SpringerDifferentials
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Linearizing the release's multiderivations

Extend one slot at a time. The induction retains a universal linear
factorization in every slot, also for partially linearized functions.
The argument uses no smoothness, freeness, rank or nonzero hypothesis.
-/
noncomputable section
namespace SpringerDifferentials
open Function PhaseTwo.ManuscriptPicard PhaseTwo.ManuscriptVolume
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {ι X Y : Type}

theorem by_slots [Fintype ι] (u : X → Y) (P : (ι → Y) → Prop)
    (base : ∀ x, P (u ∘ x))
    (step : ∀ v i, (∀ a, P (update v i (u a))) → ∀ w, P (update v i w)) :
    ∀ v, P v := by
  suffices h : ∀ S : Finset ι, ∀ v, (∀ i, i ∉ S → ∃ a, v i = u a) → P v by
    exact fun v => h Finset.univ v (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v hv
    choose a ha using fun i => hv i (Finset.notMem_empty _)
    exact (show v = u ∘ a from funext ha).symm ▸ base a
  | @insert i S _ ih =>
    intro v hv
    rw [←update_eq_self i v]
    apply step
    intro a
    apply ih
    intro j hj
    by_cases e : j = i
    · subst j
      exact ⟨a,update_self _ _ _⟩
    rw [update_of_ne e]
    exact hv j (by simp [e,hj])

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

abbrev Pair (K R : Type) [Field K] [CommRing R] [Algebra K R] := R × Ω K R

def read (S : Finset ι) (i : ι) (z : Pair K R) : Ω K R :=
  if i ∈ S then z.2 else d K R z.1

def Mixed (S : Finset ι) (f : (ι → Pair K R) → R) : Prop :=
  ∀ i x, ∃ L : Ω K R →ₗ[R] R, ∀ z, f (update x i z) = L (read S i z)

def pack (K : Type) [Field K] [Algebra K R] (a : R) : Pair K R := (a,d K R a)

theorem start {J : (ι → R) → R} (h : Jacobian K J) :
    Mixed ∅ (fun x : ι → Pair K R => J (Prod.fst ∘ x)) := by
  intro i x
  obtain ⟨L,hL,_⟩ := universal (fun a => J (update (Prod.fst ∘ x) i a))
    (h.add _ i) (by simpa only [smul_eq_mul] using h.mul (Prod.fst ∘ x) i)
    (h.constant _ i)
  refine ⟨L,fun z => ?_⟩
  simp only [comp_update]
  simpa only [read,Finset.notMem_empty,ite_false] using (hL z.1).symm

theorem next_slot {S : Finset ι} {f : (ι → Pair K R) → R} (h : Mixed S f)
    {i : ι} (hi : i ∉ S) :
    ∃ g, Mixed (insert i S) g ∧ ∀ a, g (pack K ∘ a) = f (pack K ∘ a) := by
  choose l hl using h i
  have he (x : ι → Pair K R) (z : Pair K R) :
      f (update x i z) = l x (d K R z.1) := by
    simpa only [read,hi,ite_false] using hl x z
  have hl' (x : ι → Pair K R) (z : Pair K R) : l (update x i z) = l x := by
    apply gen_ext (relations K R)
    intro a
    exact ((he (update x i z) (a,0)).symm.trans
      ((congrArg f (update_idem (a := i) (β := fun _ => Pair K R) z (a,0) x)).trans (he x (a,0))))
  refine ⟨fun x => l x (x i).2,?_,fun a => ?_⟩
  · intro j x
    by_cases e : j = i
    · subst j
      refine ⟨l x,fun z => ?_⟩
      simp only [hl',update_self,read,Finset.mem_insert_self,ite_true]
    have other (w : Ω K R) :
        ∃ L : Ω K R →ₗ[R] R, ∀ z, l (update x j z) w = L (read S j z) := by
      have hw : w ∈ Submodule.span R (Set.range (d K R)) := by rw [span]; trivial
      induction hw using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨a,rfl⟩ := hu
        obtain ⟨L,hL⟩ := h j (update x i (a,0))
        refine ⟨L,fun z => ?_⟩
        exact (he (update x j z) (a,0)).symm.trans
          ((congrArg f (update_comm e z (a,0) x)).trans (hL z))
      | zero => exact ⟨0,fun _ => by rw [map_zero]; rfl⟩
      | add _ _ _ _ hu hv =>
        obtain ⟨L,hL⟩ := hu
        obtain ⟨M,hM⟩ := hv
        exact ⟨L+M,fun z => by rw [map_add,hL,hM]; rfl⟩
      | smul r _ _ hw =>
        obtain ⟨L,hL⟩ := hw
        exact ⟨r • L,fun z => by rw [map_smul,hL]; rfl⟩
    obtain ⟨L,hL⟩ := other (x i).2
    refine ⟨L,fun z => ?_⟩
    simp only [update_of_ne (Ne.symm e),hL,read,Finset.mem_insert,e,false_or]
  have t := he (pack K ∘ a) ((pack K ∘ a) i)
  rw [update_eq_self] at t
  exact t.symm

theorem multilinear [Fintype ι] {J : (ι → R) → R} (h : Jacobian K J) :
    ∃ F : (ι → Ω K R) →ₘₗ[R] R, ∀ x, F (d K R ∘ x) = J x := by
  have build (S : Finset ι) : ∃ f : (ι → Pair K R) → R,
      Mixed S f ∧ ∀ a, f (pack K ∘ a) = J a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,start h,fun _ => rfl⟩
    | @insert i S hi ih =>
      obtain ⟨f,hf,ha⟩ := ih
      obtain ⟨g,hg,he⟩ := next_slot hf hi
      exact ⟨g,hg,fun a => (he a).trans (ha a)⟩
  obtain ⟨f,hf,ha⟩ := build Finset.univ
  let u : Ω K R → Pair K R := fun v => (0,v)
  have linear (x : ι → Pair K R) (i : ι) :
      ∃ L : Ω K R →ₗ[R] R, ∀ z, f (update x i z) = L z.2 := by
    simpa only [read,Finset.mem_univ,ite_true] using hf i x
  have erase : ∀ x : ι → Pair K R, f (u ∘ (Prod.snd ∘ x)) = f x := by
    apply by_slots u
    · exact fun _ => rfl
    intro x i ih z
    obtain ⟨L,hL⟩ := linear x i
    have t := ih z.2
    rw [comp_update,comp_update,hL] at t ⊢
    exact t
  let F : (ι → Ω K R) →ₘₗ[R] R :=
    MultilinearMap.mk' (fun x => f (u ∘ x))
      (fun x i a b => by
        obtain ⟨L,hL⟩ := linear (u ∘ x) i
        simp only [comp_update,hL,u,map_add])
      (fun x i c a => by
        obtain ⟨L,hL⟩ := linear (u ∘ x) i
        simp only [comp_update,hL,u,map_smul,RingHom.id_apply])
  exact ⟨F,fun x => (erase (pack K ∘ x)).trans (ha x)⟩

#print axioms by_slots
#print axioms next_slot
#print axioms multilinear
end SpringerDifferentials
