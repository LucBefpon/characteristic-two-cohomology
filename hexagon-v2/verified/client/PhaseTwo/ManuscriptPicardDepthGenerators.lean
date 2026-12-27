import PhaseTwo.ManuscriptPicardDepthLifts

/-!
# Avoidance with a local bound on the number of equations

A full regular sequence need not be chosen in advance. It suffices
to bound the number of local generators by the codimension.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

namespace Depth

variable {K R : Type} [Field K] [CommRing R] {P Q I J M : Ideal R} {n r : ℕ} {a b x : R}

/-- At M the equations have n generators modulo M times the equations. -/
def Conormal (M I : Ideal R) (n : ℕ) : Prop :=
  ∃ f : Fin n → R, (∀ i, f i ∈ I) ∧ I ≤ Ideal.span (Set.range f) ⊔ M*I

def LocalGenerators (I : Ideal R) (n : ℕ) : Prop :=
  ∀ M : Ideal R, M.IsMaximal → I ≤ M → Conormal M I n

theorem conormal_span (M : Ideal R) (f : Fin n → R) :
    Conormal M (Ideal.span (Set.range f)) n :=
  ⟨f,fun i => Ideal.subset_span (Set.mem_range_self i),le_sup_left⟩

theorem Conormal.sup (hi : Conormal M I n) (hj : Conormal M J r) : Conormal M (I ⊔ J) (n+r) := by
  obtain ⟨f,hf,hg⟩ := hi
  obtain ⟨u,hu,hv⟩ := hj
  let g : Fin (n+r) → R := Fin.addCases f u
  refine ⟨g,?_,sup_le (hg.trans (sup_le_sup ?_ (Ideal.mul_mono le_rfl le_sup_left)))
    (hv.trans (sup_le_sup ?_ (Ideal.mul_mono le_rfl le_sup_right)))⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa [g] using (Submodule.mem_sup_left (hf i) : f i ∈ I ⊔ J)
    | right i => simpa [g] using (Submodule.mem_sup_right (hu i) : u i ∈ I ⊔ J)
  · apply Ideal.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castAdd r i,by simp [g]⟩
  apply Ideal.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.natAdd n i,by simp [g]⟩

theorem LocalGenerators.adjoin_step (h : LocalGenerators I n) (a : R) :
    LocalGenerators (adjoin I a) (n+1) := by
  intro M hM hi
  have hc : Conormal M (Ideal.span {a}) 1 := by
    simpa only [Set.range_const] using conormal_span M (fun _ : Fin 1 => a)
  exact (h M hM (le_trans le_sup_left hi)).sup hc

open scoped Pointwise in
theorem local_multiple [IsNoetherianRing R] (hm : M.IsMaximal) (h : I ≤ Q ⊔ M*I) :
    ∃ d ∉ M, ∀ a ∈ I, d*a ∈ Q := by
  obtain ⟨d,hd,he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := M) (N := Q) (Ideal.fg_of_isNoetherianRing I) le_rfl h
  have hn : d ∉ M := fun h => (Ideal.ne_top_iff_one M).mp hm.ne_top
    (by simpa using M.sub_mem h hd)
  exact ⟨d,hn,fun a ha => he (Submodule.smul_mem_pointwise_smul a d I ha)⟩

variable (K) [Infinite K] [Algebra K R] [IsNoetherianRing R]
include K

theorem local_avoid (hc : Codim I n) (hg : LocalGenerators I n)
    (hp : P ∈ associated I) (hr : Grade P ⊥ (n+1)) : False := by
  obtain ⟨hP,x,hx⟩ := hp
  obtain ⟨M,hM,hpm⟩ := Ideal.exists_le_maximal P hP.ne_top
  have him : I ≤ M := le_trans (show I ≤ P by rw [hx]; exact le_ann _ _) hpm
  obtain ⟨f,hf,he⟩ := hg M hM him
  obtain ⟨Q,s,_,hq,hf'⟩ := lifts K hc him .done bot_le (Nat.zero_add _) f hf
  have hl : I ≤ Q ⊔ M*I := he.trans (sup_le
    (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf' i)) le_sup_right)
  obtain ⟨d,hd,hu⟩ := local_multiple hM hl
  have hz : d*x ∈ Q := by
    apply cancel s hr
    intro a ha
    rw [mul_left_comm]
    exact hu _ (show a ∈ annihilator I x from hx ▸ ha)
  exact hd (hpm (show d ∈ P by rw [hx]; exact hq hz))

theorem membership_local (hc : Codim I n) (hg : LocalGenerators I n)
    (hk : Codim J (n+1)) (hx : J ≤ (annihilator I x).radical) : x ∈ I := by
  by_contra hn
  obtain ⟨P,hP,hx'⟩ := associated_above I hn
  have hi : J ≤ P := hx.trans ((Ideal.radical_mono hx').trans hP.1.radical.le)
  exact local_avoid K hc hg hP (hk P hP.1 hi)

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
