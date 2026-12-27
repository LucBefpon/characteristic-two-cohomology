import PhaseTwo.GaloisFiltrationStep
import PhaseTwo.GaloisFiltrationSupport

/-! # Strict countable filtrations by individual orbit modules -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)

include b in
theorem Columns.series (q : ℕ) (m : ℤ) :
    CharTwo.Chain (r.Link X (fun _ => ⊥)) (level U D q (m-1)) (level U D q m) := by
  classical
  obtain ⟨S,hS,hs⟩ := r.cover b q m
  rw [← hS]
  clear hS
  induction S using Finset.induction_on with
  | empty =>
    rw [r.cut_empty]
    exact CharTwo.Chain.refl _
  | @insert a S ha ih =>
    obtain ⟨hd,hm⟩ := hs a (Finset.mem_insert_self _ _)
    refine (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))).snoc ?_
    simpa only [hd,hm] using r.next b S a ha

structure Columns.Filtration (X : H.AlgebraAction R) (base : ℕ → Submodule K R)
    (T : Submodule K R) where
  stage : ℕ → Submodule K R
  zero : stage 0 = ⊥
  mono : Monotone stage
  le : ∀ n, stage n ≤ T
  exhaustive : ∀ x ∈ T, ∃ n, x ∈ stage n
  strict : LeviCheck.StrictStages T stage
  stable : ∀ n, X.rep.CoeffStable (stage n)
  step : ∀ n, r.Link X base (stage n) (stage (n+1))

variable {r} {base : ℕ → Submodule K R} {T : Submodule K R}

theorem strictify {f : ℕ → Submodule K R}
    (hz : f 0 = ⊥) (hl : ∀ n, f n ≤ T) (he : ∀ x ∈ T, ∃ n, x ∈ f n)
    (hf : ∀ n, Module.Finite K (f n)) (hs : ∀ n, r.Link X base (f n) (f (n+1))) :
    ∃ J : r.Filtration X base T, ∀ n, ∃ i, J.stage i = f n := by
  have hm : Monotone f := monotone_nat_of_le_succ fun n => (hs n).1
  have ht (n) : X.rep.CoeffStable (f n) := by
    cases n with
    | zero =>
      rw [hz]
      exact stable_bot _
    | succ n => exact (hs n).2.1
  obtain ⟨j,hj,hj',hj'',hk,hr⟩ := LeviCheck.reindex f hm hl he hf hs
  refine ⟨⟨f ∘ j,by rw [Function.comp_apply,hj,hz],hm.comp hj'.monotone,
    fun _ => hl _,?_,hj'',fun _ => ht _,hk⟩,hr⟩
  intro x hx
  obtain ⟨n,hn⟩ := he x hx
  obtain ⟨i,hi⟩ := hr n
  exact ⟨i,hi.ge hn⟩

theorem join {f : ℕ → Submodule K R} (hz : f 0 = ⊥) (hl : ∀ n, f n ≤ T)
    (he : ∀ x ∈ T, ∃ n, x ∈ f n) (hf : ∀ n, Module.Finite K (f n))
    (hs : ∀ n, X.rep.CoeffStable (f n))
    (hc : ∀ n, CharTwo.Chain (r.Link X base) (f n) (f (n+1))) :
    ∃ J : r.Filtration X base T, ∀ n, ∃ i, J.stage i = f n := by
  let B (P Q : Submodule K R) := r.Link X base P Q ∧ Q ≤ T ∧ Module.Finite K Q
  have bounded (n : ℕ) : CharTwo.Chain B (f n) (f (n+1)) := by
    refine ABDegree.series_induction (C := fun Q =>
      Q ≤ T → Module.Finite K Q → CharTwo.Chain B (f n) Q) (hc n)
      (fun _ _ => CharTwo.Chain.refl _) ?_ (hl _) (hf _)
    intro P Q _ ih h hq hQ
    have hp := Module.Finite.of_injective (Submodule.inclusion h.1)
      (Submodule.inclusion_injective _)
    exact (ih (le_trans h.1 hq) hp).snoc ⟨h,hq,hQ⟩
  obtain ⟨g,hg,ha,hg'⟩ := CharTwo.Chain.join f bounded
    (fun n => ⟨⟨le_rfl,hs _,Or.inl rfl⟩,hl n,hf n⟩)
  have hle (n : ℕ) : g n ≤ T ∧ Module.Finite K (g n) := by
    cases n with
    | zero => rw [hg]; exact ⟨hl _,hf _⟩
    | succ n => exact (ha n).2
  have hex : ∀ x ∈ T, ∃ n, x ∈ g n := by
    intro x hx
    obtain ⟨n,hn⟩ := he x hx
    obtain ⟨k,hk⟩ := hg' n
    exact ⟨k,hk.ge hn⟩
  obtain ⟨J,hJ⟩ := strictify (hg.trans hz) (fun n => (hle n).1) hex
    (fun n => (hle n).2) (fun n => (ha n).1)
  refine ⟨J,fun n => ?_⟩
  obtain ⟨k,hk⟩ := hg' n
  obtain ⟨i,hi⟩ := hJ k
  exact ⟨i,hi.trans hk⟩

end PhaseTwo.GaloisFiltration
