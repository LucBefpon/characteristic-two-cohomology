import PhaseTwo.HeightKernelCount

/-! # The dimension formula for finite prefixes of an arbitrary good filtration -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}


open scoped Classical

theorem section_rank [Module.Finite K Q] (s : Section d V P Q μ) :
    Module.finrank K Q = Module.finrank K P + Module.finrank K (d.nabla μ) := by
  refine rank_short (Submodule.inclusion_injective s.le) ?_ s.onto
  rw [Submodule.range_inclusion]
  exact Submodule.ext fun x => s.ker x

/-- A finite set of labels with positive multiplicity suffices in the dimension formula.
The equality is unchanged when further labels are included. -/
def RankFormula (d : F.Data) (V : L.Representation M) (S : Submodule K M) : Prop :=
  ∃ I : Finset F.P, (∀ μ, μ ∈ I ↔ 0 < multiplicity d V S μ) ∧
    ∀ T : Finset F.P, I ⊆ T → Module.finrank K S =
      ∑ μ ∈ T, multiplicity d V S μ * Module.finrank K (d.nabla μ)

theorem rank_step [Module.Finite K Q] (cell : BigCell d.weights) (con : d.ContractsBoth)
    (h : Series d V ⊥ P) (s : Section d V P Q α) (hne : P ≠ Q)
    (hr : RankFormula d V P) : RankFormula d V Q := by
  obtain ⟨I,hi,ht⟩ := hr
  have he (μ : F.P) : multiplicity d V Q μ =
      multiplicity d V P μ + if μ = α then 1 else 0 := by
    by_cases e : μ = α
    · rw [ite_eq_left e,e]
      exact count_section cell con h s hne
    rw [ite_eq_right e,add_zero,multiplicity,topWeight_other cell con s e]
    rfl
  refine ⟨insert α I,fun μ => ?_,fun T hT => ?_⟩
  · rw [Finset.mem_insert,hi,he]
    by_cases e : μ = α <;> simp [e]
  have ha : α ∈ T := hT (Finset.mem_insert_self _ _)
  rw [section_rank s,ht T (fun a h => hT (Finset.mem_insert_of_mem h))]
  simp only [he,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq',ite_eq_left ha]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem prefix_rank (red : L.Reductive) (J : GoodFiltrationSub d V S) (n : ℕ) :
    RankFormula d V (J.stage n) := by
  let o := d.orderSectionData red
  have hs (i : ℕ) : Link d V (J.stage i) (J.stage (i+1)) :=
    ⟨J.mono (Nat.le_succ i),J.stable _,J.factor _⟩
  induction n with
  | zero =>
    rw [J.zero]
    have hz (μ : F.P) : multiplicity d V ⊥ μ = 0 := by
      rw [multiplicity,topWeight,bot_inf_eq,bot_inf_eq]
      simp
    exact ⟨∅,by simp [hz],fun T _ => by simp [hz]⟩
  | succ n ih =>
    by_cases hne : J.stage n = J.stage (n+1)
    · rw [← hne]
      exact ih
    let := LeviCheck.finite_stage red d _ _ J.zero hs (n+1)
    rcases J.factor n with he | ⟨α,ha,q,ho,hk,he⟩
    · exact (hne he).elim
    let z : Section d V (J.stage n) (J.stage (n+1)) α :=
      ⟨J.mono (Nat.le_succ n),J.stable _,ha,q,ho,hk,he⟩
    exact rank_step o.big (o.parameters.contracts o.positive) (stage_series J n) z hne ih


end
end PhaseTwo.HeightKernel
