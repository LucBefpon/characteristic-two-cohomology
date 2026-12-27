import PhaseTwo.NormalOrbitOccurrence

/-! # A strict rational filtration over the original field -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B E : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B] {G : AffineGroup K A}
    {red : G.Reductive} {X : G.AlgebraAction B}
open HeightField HeightKernel Isotypic

variable (p : ∀ m, Pieces red X m)
    {P Q : Submodule K B}

open scoped Classical

def Step (P Q : Submodule K B) (l : Label p) : Prop :=
  Nonempty (GaloisFiltration.Factor X.rep (p l.1).pair.layer P Q ((p l.1).space l.2)) ∧
  (∀ c, Appears p P Q c ↔ c = l) ∧
  ∃ S : Finset (p l.1).I, l.2 ∉ S ∧ P = (p l.1).cut S ∧ Q = (p l.1).cut (insert l.2 S)

def Link (P Q : Submodule K B) : Prop :=
  P ≤ Q ∧ X.rep.CoeffStable Q ∧ (P = Q ∨ ∃ l, Step p P Q l)

theorem chain (m : ℤ) :
    CharTwo.Chain (Link p) (bound red X (m-1)) (bound red X m) := by
  let := (p m).finite
  let := Fintype.ofFinite (p m).I
  suffices ∀ S : Finset (p m).I, CharTwo.Chain (Link p) (bound red X (m-1)) ((p m).cut S) by
    simpa only [(p m).cut_all] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [(p m).cut_empty ((height red X).mono (by omega))]
    exact CharTwo.Chain.refl _
  | @insert i S hi ih =>
    obtain ⟨v⟩ := (p m).next hi
    exact ih.snoc ⟨v.le,v.stable,Or.inr ⟨⟨m,i⟩,⟨v⟩,appears_cut p m S i hi,S,hi,rfl,rfl⟩⟩

theorem finite_link (fin : ∀ m, Module.Finite K (Layer red X m)) (h : Link p P Q)
    [Module.Finite K P] : Module.Finite K Q := by
  rcases h.2.2 with rfl | ⟨l,⟨v⟩,_⟩
  · infer_instance
  let := fin l.1
  have ex : Function.Exact (Submodule.inclusion v.le) v.map := by
    apply LinearMap.exact_iff.mpr
    rw [Submodule.range_inclusion]
    exact Submodule.ext fun x => v.ker x
  exact Module.Finite.of_exact ex v.onto

structure Filtration (p : ∀ m, Pieces red X m) where
  stage : ℕ → Submodule K B
  zero : stage 0 = ⊥
  mono : Monotone stage
  exhaustive : ∀ x, ∃ n, x ∈ stage n
  strict : LeviCheck.StrictStages ⊤ stage
  stable : ∀ n, X.rep.CoeffStable (stage n)
  step : ∀ n, Link p (stage n) (stage (n+1))
  heights : ∀ m, ∃ n, stage n = bound red X m

theorem assemble (neg : bound red X (-1) = ⊥) (fin : ∀ m, Module.Finite K (Layer red X m)) :
    Nonempty (Filtration p) := by
  let T := fun n : ℕ => bound red X ((n:ℤ)-1)
  have hc (n : ℕ) : CharTwo.Chain (Link p) (T n) (T (n+1)) := by
    unfold T
    rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
    exact chain p n
  obtain ⟨f,hz,hf,hr⟩ := CharTwo.Chain.join T hc
    (fun n => ⟨le_rfl,height_stable red X _,Or.inl rfl⟩)
  have hzero : f 0 = ⊥ := hz.trans (by simpa only [T,Nat.cast_zero,zero_sub] using neg)
  have hm := monotone_nat_of_le_succ (fun n => (hf n).1)
  have hs (n : ℕ) : X.rep.CoeffStable (f n) := by
    cases n with
    | zero => rw [hz]; exact height_stable red X _
    | succ n => exact (hf n).2.1
  have hfin (n : ℕ) : Module.Finite K (f n) := by
    induction n with
    | zero => rw [hzero]; infer_instance
    | succ n ih => exact finite_link p fin (hf n)
  have he (x : B) : ∃ n, x ∈ f n := by
    obtain ⟨m,hx⟩ := (height red X).exhaustive x
    obtain ⟨n,hn⟩ := hr (m.toNat + 1)
    exact ⟨n,hn.symm ▸ (show x ∈ T (m.toNat+1) from
      (height red X).mono (by omega : m ≤ (↑(m.toNat+1 : ℕ) : ℤ)-1) hx)⟩
  obtain ⟨j,hj,hj',hst,hstep,hcover⟩ := LeviCheck.reindex f hm (fun _ => le_top)
    (fun x _ => he x) hfin hf
  refine ⟨⟨f ∘ j,by rw [Function.comp_apply,hj,hzero],hm.comp hj'.monotone,?_,
    hst,fun n => hs (j n),hstep,?_⟩⟩
  · intro x
    obtain ⟨n,hn⟩ := he x
    exact ⟨n,hm (hj'.id_le n) hn⟩
  intro m
  by_cases h : 0 ≤ m
  · obtain ⟨n,hn⟩ := hr (m.toNat+1)
    obtain ⟨k,hk⟩ := hcover n
    exact ⟨k,hk.trans (hn.trans (by
      unfold T
      rw [show (↑(m.toNat+1 : ℕ) : ℤ)-1 = m by omega]))⟩
  have hb : bound red X m = ⊥ := le_bot_iff.mp
    (((height red X).mono (show m ≤ -1 by omega)).trans neg.le)
  exact ⟨0,(congrArg f hj).trans (hzero.trans hb.symm)⟩

end PhaseTwo.NormalOrbit
