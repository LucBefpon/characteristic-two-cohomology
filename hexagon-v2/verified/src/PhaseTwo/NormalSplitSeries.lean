import PhaseTwo.NormalSplitBorel

/-! # A split good filtration by actual rational ground subquotients -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open HeightField GaloisFiltration

section
variable [Infinite L]

def Step (d : F.Data) (X : G.AlgebraAction B) (P Q : Submodule K B) : Prop :=
  (P = Q ∧ X.rep.CoeffStable Q) ∨
  ∃ a : F.P, d.Dominant a ∧ Nonempty (Factor X.rep G.leftRegular.rep P Q (induced d a))

variable {P Q : Submodule K B}

theorem Step.le (h : Step d X P Q) : P ≤ Q := by
  rcases h with ⟨e,_⟩ | ⟨_,_,⟨v⟩⟩
  · exact e.le
  exact v.le

theorem Step.stable (h : Step d X P Q) : X.rep.CoeffStable Q := by
  rcases h with ⟨_,h⟩ | ⟨_,_,⟨v⟩⟩
  · exact h
  exact v.stable

structure Series (d : F.Data) (X : G.AlgebraAction B) where
  stage : ℕ → Submodule K B
  zero : stage 0 = ⊥
  mono : Monotone stage
  exhaustive : ∀ x, ∃ n, x ∈ stage n
  stable : ∀ n, X.rep.CoeffStable (stage n)
  factor : ∀ n, Step d X (stage n) (stage (n+1))

end

variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open HeightField

def Strong (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction B) : Prop :=
  ∃ J : Series d X, LeviCheck.StrictStages ⊤ J.stage ∧
    ∀ m : ℤ, ∃ n, J.stage n = (height red X).space m

variable {hb}

theorem Level.chain (q : Level red X Y d m hb) :
    CharTwo.Chain (Step d X) ((height red X).space (m-1)) ((height red X).space m) := by
  classical
  suffices ∀ s ⊆ q.labels, CharTwo.Chain (Step d X) (q.cut ∅) (q.cut s) by
    simpa only [q.cut_empty,q.cut_full] using this q.labels (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => CharTwo.Chain.refl _
  | insert i s hi ih =>
    intro hm
    have ht := hm (Finset.mem_insert_self i s)
    exact (ih ((Finset.subset_insert i s).trans hm)).snoc
      (Or.inr ⟨i.val,i.property.2,⟨q.factor ⟨i,ht⟩ s hi⟩⟩)

omit [CharP K 2] in
include hs red in
theorem Series.finite (J : Series d X) (n : ℕ) : Module.Finite K (J.stage n) := by
  induction n with
  | zero => rw [J.zero]; infer_instance
  | succ n ih =>
    rcases J.factor n with ⟨e,_⟩ | ⟨a,_,⟨v⟩⟩
    · exact e ▸ ih
    let := (section_rank hs red d a).1
    have ex : Function.Exact (Submodule.inclusion v.le) v.map := by
      apply LinearMap.exact_iff.mpr
      rw [Submodule.range_inclusion]
      exact Submodule.ext fun x => v.ker x
    exact Module.Finite.of_exact ex v.onto

include hs in
theorem of_levels (red : G.Reductive) (h₀ : (height red X).space (-1) = ⊥)
    (lev : ∀ n : ℕ, Nonempty (Level red X Y d n hb)) : Strong red d X := by
  let Q := height red X
  let T := fun n : ℕ => Q.space ((n:ℤ)-1)
  have hc (n : ℕ) : CharTwo.Chain (Step d X) (T n) (T (n+1)) := by
    unfold T
    rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
    exact (Classical.choice (lev n)).chain
  obtain ⟨f,hz,hf,hr⟩ := CharTwo.Chain.join T hc
    (fun n => Or.inl ⟨rfl,height_stable red X _⟩)
  have hzero : f 0 = ⊥ := hz.trans (by simpa only [T,Nat.cast_zero,zero_sub] using h₀)
  have hm := monotone_nat_of_le_succ (fun n => (hf n).le)
  have hs' (n : ℕ) : X.rep.CoeffStable (f n) := by
    cases n with
    | zero => rw [hz]; exact height_stable red X _
    | succ n => exact (hf n).stable
  have he (x : B) : ∃ n, x ∈ f n := by
    obtain ⟨m,hx⟩ := Q.exhaustive x
    obtain ⟨n,hn⟩ := hr (m.toNat + 1)
    exact ⟨n,hn.symm ▸ (show x ∈ T (m.toNat+1) from
      Q.mono (by omega : m ≤ (↑(m.toNat+1 : ℕ) : ℤ)-1) hx)⟩
  let J : Series d X := ⟨f,hzero,hm,he,hs',hf⟩
  obtain ⟨j,hj,hj',hst,hstep,hcover⟩ := LeviCheck.reindex f hm (fun _ => le_top)
    (fun x _ => he x) (J.finite hs (red := red)) hf
  refine ⟨⟨f ∘ j,by rw [Function.comp_apply,hj,hzero],hm.comp hj'.monotone,?_,
    fun n => hs' (j n),hstep⟩,hst,?_⟩
  · intro x
    obtain ⟨n,hn⟩ := he x
    exact ⟨n,hm (hj'.id_le n) hn⟩
  intro m
  by_cases hm : 0 ≤ m
  · obtain ⟨n,hn⟩ := hr (m.toNat+1)
    obtain ⟨k,hk⟩ := hcover n
    exact ⟨k,hk.trans (hn.trans (by
      unfold T
      rw [show (↑(m.toNat+1 : ℕ) : ℤ)-1 = m by omega]))⟩
  have hb' : Q.space m = ⊥ := le_bot_iff.mp ((Q.mono (show m ≤ -1 by omega)).trans h₀.le)
  exact ⟨0,(congrArg f hj).trans (hzero.trans hb'.symm)⟩

end PhaseTwo.NormalSplit
