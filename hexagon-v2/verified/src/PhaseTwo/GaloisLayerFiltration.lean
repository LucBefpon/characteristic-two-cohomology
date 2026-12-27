import PhaseTwo.GaloisLayerStep

/-! # Refining one height and joining finite chains while retaining every cutoff -/

noncomputable section
namespace PhaseTwo.GaloisLayer
open CharTwo CharTwo.AffineGroup HeightKernel GaloisFiltration
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
    {H : AffineGroup K A} {V : H.Representation M} {T P Q : Submodule K M}
    {D : ℕ → Submodule K M} {R : ℕ → ℤ → Submodule K M}

variable (b : Basis T D R) (a : Layers V R)

include b in
theorem series (q : ℕ) (m : ℤ) :
    CharTwo.Chain (Link a (fun _ => ⊥)) (R q (m-1)) (R q m) := by
  let d := a q m
  let := d.finite
  let := Fintype.ofFinite d.I
  suffices h : ∀ S : Finset d.I, CharTwo.Chain (Link a (fun _ => ⊥)) (R q (m-1)) (d.cut S) by
    simpa only [d.cut_all] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [d.cut_empty (b.mono q (by omega))]
    exact CharTwo.Chain.refl _
  | @insert i S hi ih => exact ih.snoc (next_link b a q m S i hi)

structure Filtration (base : ℕ → Submodule K M)
    (T : Submodule K M) where
  stage : ℕ → Submodule K M
  zero : stage 0 = ⊥
  mono : Monotone stage
  le : ∀ n, stage n ≤ T
  exhaustive : ∀ x ∈ T, ∃ n, x ∈ stage n
  strict : LeviCheck.StrictStages T stage
  stable : ∀ n, V.CoeffStable (stage n)
  step : ∀ n, Link a base (stage n) (stage (n+1))

variable {a} {base : ℕ → Submodule K M} {T : Submodule K M}

theorem strictify {f : ℕ → Submodule K M}
    (hz : f 0 = ⊥) (hl : ∀ n, f n ≤ T) (he : ∀ x ∈ T, ∃ n, x ∈ f n)
    (hf : ∀ n, Module.Finite K (f n)) (hs : ∀ n, Link a base (f n) (f (n+1))) :
    ∃ J : Filtration a base T, ∀ n, ∃ i, J.stage i = f n := by
  have hm : Monotone f := monotone_nat_of_le_succ fun n => (hs n).1
  have ht (n) : V.CoeffStable (f n) := by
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

theorem join {f : ℕ → Submodule K M} (hz : f 0 = ⊥) (hl : ∀ n, f n ≤ T)
    (he : ∀ x ∈ T, ∃ n, x ∈ f n) (hf : ∀ n, Module.Finite K (f n))
    (hs : ∀ n, V.CoeffStable (f n))
    (hc : ∀ n, CharTwo.Chain (Link a base) (f n) (f (n+1))) :
    ∃ J : Filtration a base T, ∀ n, ∃ i, J.stage i = f n := by
  let B (P Q : Submodule K M) := Link a base P Q ∧ Q ≤ T ∧ Module.Finite K Q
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

end PhaseTwo.GaloisLayer
