import CharTwo.LocalUnipotentFlag

/-!
# A faithful matrix group with central two-powers is solvable

Conjugation on the linear span of the group has unipotent image.
A complete invariant flag makes a term of the derived series act
trivially on that span. Faithfulness puts that term in the center.
-/
namespace CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    {π : Action K H V} {k : ℕ}

theorem matrixSpan_stable (π : Action K H V) :
    Weights.Stable (endConjugation π) (matrixSpan π) :=
  fun b _ hf => matrixSpan_mul π (matrixSpan_mem π b) (matrixSpan_mul π hf
    (matrixSpan_mem π b⁻¹))

theorem matrixSpan_center {g : H} (hc : g ∈ Subgroup.center H) :
    (matrixSpan_stable π).restrict g = 1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change endConjugation π g v.val = v.val
  have hle : matrixSpan π ≤ (endConjugation π g).eigenspace 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul,endConjugation_eq]
    intro w
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
      Subgroup.mem_center_iff.mp hc b]
  simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp (hle v.property)

theorem center_of_matrixSpan (hi : Function.Injective π) (g : H)
    (he : (matrixSpan_stable π).restrict g = 1) : g ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro b
  have hh : endConjugation π g (π b) = π b :=
    congrArg Subtype.val (LinearMap.congr_fun he ⟨π b,matrixSpan_mem π b⟩)
  apply hi
  rw [map_mul,map_mul]
  exact LinearMap.ext fun v => ((endConjugation_eq π g _).mp hh v).symm

variable [IsAlgClosed K] [CharP K 2] [Module.Finite K V]

theorem unipotent_chain (hu : ∀ g : H, π g ^ (2^k : ℕ) = 1) :
    ∃ W, Chain π W (Module.finrank K V) := by
  let S := {W : Submodule K V // Weights.Stable π W}
  have step (W : S) :
      ∃ U : S, U.val ≤ W.val ∧ Module.finrank K U.val = Module.finrank K W.val - 1 := by
    by_cases hz : W.val = ⊥
    · exact ⟨W,le_rfl,by rw [Submodule.finrank_eq_zero.mpr hz]⟩
    let : Nontrivial W.val := Submodule.nontrivial_iff_ne_bot.mpr hz
    have hp (g : H) : W.property.restrict g ^ (2^k : ℕ) = 1 := by
      rw [← map_pow]
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change π (g^(2^k : ℕ)) x.val = x.val
      rw [map_pow,hu,one_apply_eq_self]
    obtain ⟨U,hs,hd⟩ := unipotent_hyperplane hp
    exact ⟨⟨_,W.property.map_subtype hs⟩,W.val.map_subtype_le U,by
      rw [Submodule.finrank_map_subtype_eq,← hd,Nat.add_sub_cancel]⟩
  choose f hf hr using step
  let s : ℕ → S := Nat.rec ⟨⊤,fun _ _ _ => Submodule.mem_top⟩ (fun _ => f)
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

theorem central_power_solvable (hi : Function.Injective π)
    (hc : ∀ g : H, g ^ (2^k : ℕ) ∈ Subgroup.center H) : Group.IsSolvable H := by
  let ρ := (matrixSpan_stable π).restrict
  have hu (g : H) : ρ g ^ (2^k : ℕ) = 1 := by
    rw [← map_pow]
    exact matrixSpan_center (hc g)
  obtain ⟨W,h⟩ := unipotent_chain hu
  let n := Module.finrank K (matrixSpan π)
  have hz : Subgroup.derivedSeries H n ≤ Subgroup.center H := by
    intro g hg
    apply center_of_matrixSpan hi
    apply LinearMap.ext
    intro v
    have he := h.derived n hg 0 v (by rw [h.start];exact Submodule.mem_top)
    rw [zero_add,h.finish,Submodule.mem_bot,sub_eq_zero] at he
    exact he
  refine ⟨n+1,bot_unique (Subgroup.commutator_le.mpr fun g hg b _ => ?_)⟩
  rw [Subgroup.mem_bot,commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp (hz hg) b).symm

end
end CharTwo.Symbol
