import PhaseTwo.ManuscriptPicardLineNeutral
import PhaseTwo.ManuscriptPicardPower

/-! # Commutators in a connected solvable algebraic subgroup have p-power order -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

open scoped commutatorElement

variable [Algebra.FiniteType K A] [IsAlgClosed K]
    {S : Subgroup (G.Point K)}

theorem flag [Module.Finite K V] {π : CharTwo.Symbol.Action K S V}
    (hs : G.SolvableConnected S) (hr : RegularOn π) :
    ∃ W, Chain π W (Module.finrank K V) := by
  let U := {W : Submodule K V // Weights.Stable π W}
  have step (W : U) :
      ∃ Y : U, Y.val ≤ W.val ∧ Module.finrank K Y.val = Module.finrank K W.val - 1 := by
    by_cases hz : W.val = ⊥
    · exact ⟨W,le_rfl,by rw [Submodule.finrank_eq_zero.mpr hz]⟩
    let : Nontrivial W.val := Submodule.nontrivial_iff_ne_bot.mpr hz
    obtain ⟨f,hf,hh⟩ := hs.hyperplane (hr.restrict W.property)
    have he : f.range = ⊤ := LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hf)
    have hd := LinearMap.finrank_range_add_finrank_ker f
    rw [he,finrank_top,Module.finrank_self,add_comm] at hd
    exact ⟨⟨_,W.property.map_subtype hh⟩,W.val.map_subtype_le f.ker,by
      rw [Submodule.finrank_map_subtype_eq,← hd,Nat.add_sub_cancel]⟩
  choose f hf hr using step
  let s : ℕ → U := Nat.rec ⟨⊤,fun _ _ _ => Submodule.mem_top⟩ (fun _ => f)
  let W (i : ℕ) := (s i).val
  refine ⟨W,fun i => (s i).property,antitone_nat_of_succ_le fun i => hf (s i),rfl,?_⟩
  intro i hi
  induction i with
  | zero =>
    change Module.finrank K (⊤ : Submodule K V) + 0 = _
    rw [finrank_top,add_zero]
  | succ i ih =>
    have hh : Module.finrank K (W (i+1)) = Module.finrank K (W i) - 1 := hr (s i)
    rw [hh]
    specialize ih (by omega)
    omega

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem comm_nilpotent [Module.Finite K V] {H : Type} [Group H]
    {π : CharTwo.Symbol.Action K H V} {n : ℕ} {W : ℕ → Submodule K V}
    (h : Chain π W n) (x y : H) : (π ⁅x,y⁆ - 1)^n = 0 := by
  let u := π ⁅x,y⁆ - 1
  have he (v : V) (i : ℕ) : (u^i) v ∈ W i := by
    induction i with
    | zero => rw [h.start]; trivial
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact h.comm_one x y _ _ ih
  apply LinearMap.ext
  intro v
  have hh := he v n
  rw [h.finish,Submodule.mem_bot] at hh
  exact hh

theorem comm_power (p : ℕ) [Fact p.Prime] [CharP K p] (hs : G.SolvableConnected S)
    (x y : G.Point K) (hx : x ∈ S) (hy : y ∈ S) : Power p ⁅x,y⁆ := by
  obtain ⟨V,π,_,hr,hi⟩ := G.finite_faithful
  obtain ⟨W,hW⟩ := flag hs (hr.onSubgroup S)
  let n := Module.finrank K V
  have hn : (π ⁅x,y⁆ - 1)^n = 0 := comm_nilpotent hW ⟨x,hx⟩ ⟨y,hy⟩
  have hle : n ≤ p^n := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
  have he := pow_eq_zero_of_le hle hn
  rw [difference_power (K := K) (π ⁅x,y⁆) n,← map_pow,sub_eq_zero] at he
  exact ⟨n,hi (he.trans (map_one _).symm)⟩

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
