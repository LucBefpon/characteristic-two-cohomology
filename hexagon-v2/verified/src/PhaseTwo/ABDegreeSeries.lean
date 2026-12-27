import PhaseTwo.AB
import LeviCheck.FiniteCriterion

/-! # Finite good filtrations and the first occurrence of a weight -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


abbrev Link (d : F.Data) (V : L.Representation M) :=
  Refine.Step d (fun g (x : M) => V.onPoints g x)

abbrev Series (d : F.Data) (V : L.Representation M) :=
  CharTwo.Chain (Link d V)

theorem series_induction {D : Type} {R : D → D → Prop} {a b : D}
    {C : D → Prop} (h : CharTwo.Chain R a b) (init : C a)
    (step : ∀ x y : D, CharTwo.Chain R a x → C x → R x y → C y) : C b := by
  obtain ⟨n,f,h₀,rfl,hs⟩ := h
  suffices ∀ i ≤ n, C (f i) from this _ le_rfl
  intro i
  induction i with
  | zero => intro _; rwa [h₀]
  | succ i ih =>
    intro hi
    exact step (f i) (f (i+1)) ⟨i,f,h₀,rfl,fun j hj => hs j (by omega)⟩
      (ih (by omega)) (hs i hi)

theorem Series.trans (h : Series d V P Q) (h' : Series d V Q U) : Series d V P U :=
  series_induction (C := Series d V P) h' h fun _ _ _ c s => CharTwo.Chain.snoc c s

theorem Series.le (h : Series d V P Q) : P ≤ Q :=
  series_induction (C := fun s => P ≤ s) h le_rfl fun _ _ _ c s => le_trans c s.1

theorem Series.stable (h : Series d V ⊥ U) : Weights.Stable V.onPoints U := by
  apply series_induction (C := Weights.Stable V.onPoints) h
  · intro g x hx
    rw [(Submodule.mem_bot K).mp hx,map_zero]
    exact Submodule.zero_mem _
  exact fun _ _ _ _ s => s.2.choose

def Occurs (d : F.Data) (V : L.Representation M) (μ : F.P) (U : Submodule K M) : Prop :=
  ∃ x ∈ U, x ≠ 0 ∧ x ∈ d.weight V μ

/-- Locate the earliest successive quotient on which the chosen weight occurs. -/
theorem first_step (h : Series d V ⊥ U) (hμ : Occurs d V μ U) :
    ∃ P Q, Series d V ⊥ P ∧ Link d V P Q ∧
      Series d V Q U ∧ ¬ Occurs d V μ P ∧ Occurs d V μ Q := by
  refine series_induction (C := fun S => Occurs d V μ S →
    ∃ P Q, Series d V ⊥ P ∧ Link d V P Q ∧
      Series d V Q S ∧ ¬ Occurs d V μ P ∧ Occurs d V μ Q) h ?_ ?_ hμ
  · rintro ⟨x,hx,hn,_⟩
    exact (hn ((Submodule.mem_bot K).mp hx)).elim
  intro S T c ih hs ht
  by_cases hS : Occurs d V μ S
  · obtain ⟨P,Q,h₁,h₂,h₃,h₄,h₅⟩ := ih hS
    exact ⟨P,Q,h₁,h₂,h₃.snoc hs,h₄,h₅⟩
  exact ⟨S,T,c,hs,CharTwo.Chain.refl _,hS,ht⟩


end
end PhaseTwo.ABDegree
