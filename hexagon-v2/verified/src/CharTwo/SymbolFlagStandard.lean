import CharTwo.SymbolFlagDet

/-!
# A nonempty projective cone with solvable line stabilizers
-/
namespace CharTwo.Projective.FlagForm
open Symbol
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H] {n : ℕ}
    (b : Module.Basis (Fin n) K V)

theorem leading_flag (k : Fin n) : LinearMap.ker (leading b k) ≤ flag (standard b) (k.val+1) := by
  rintro v hv ⟨j,i⟩ hj x
  apply standard_row
  funext l
  change j.val < k.val+1 at hj
  exact congrFun (LinearMap.mem_ker.mp hv)
    (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ hj)) l)

theorem flag_block (y : FlagForm K V n) (x : Slots n → V) (k : Fin n) :
    flag y (k.val+1) ≤ LinearMap.ker (block y x k) := by
  intro v hv
  apply LinearMap.mem_ker.mpr
  funext j
  exact hv ⟨k,j⟩ (Nat.lt_succ_self _) x

variable [Module.Finite K V]

theorem standard_coherent : Coherent (standard b) := by
  refine ⟨standard_alt b,fun k x hx => ?_⟩
  let L := leading b k
  let N := block (standard b) x k
  have hle : L.ker ≤ N.ker := (leading_flag b k).trans (flag_block _ _ _)
  have he : L.ker = N.ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have h1 : Module.finrank K N.ker + (k.val+1) = Module.finrank K V :=
      (standard_alt b).rank hx k
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    have h3 : Module.finrank K L.range ≤ k.val+1 := by
      simpa only [Module.finrank_pi,Fintype.card_fin] using Submodule.finrank_le L.range
    omega
  exact he ▸ leading_flag b k

theorem cone (π : Action K H V) :
    Cone (Form.act (Slots (Module.finrank K V)) π)
      {y : FlagForm K V (Module.finrank K V) | Coherent y} := by
  let b := Module.finBasis K V
  exact ⟨closed _ _ _,stable _ _,standard b,standard_coherent b,standard_ne b⟩

theorem Coherent.solvable {y : FlagForm K V n} (hy : Coherent y) (hn : y ≠ 0)
    (hd : Module.finrank K V = n) {π : Action K H V} (hf : Function.Injective π)
    (B : Subgroup H) (hb : ∀ g ∈ B, ∃ c : K, Form.act (Slots n) π g y = c • y) :
    Group.IsSolvable B := by
  have h : Symbol.Chain (π.comp B.subtype) (flag y) n := by
    refine ⟨fun m g v hv => ?_,descending _,first _,hy.rank hn hd⟩
    obtain ⟨c,hc⟩ := hb g.val g.property
    have hc' : c ≠ 0 := fun he => action_nonzero _ hn g.val (hc.trans (by rw [he,zero_smul]))
    exact flag_stable hc' hc m hv
  exact h.solvable (hf.comp Subtype.val_injective)

end
end CharTwo.Projective.FlagForm
