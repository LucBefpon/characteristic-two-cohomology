import PhaseTwo.ManuscriptEarlyKoszulQuotient

/-! # Lowering the homological index across a free cover -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]
variable {C : Type} [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]

variable {M : Parts R B} {N : Parts R C} {p : B →ₗ[A] C}

theorem Arrow.boundary (hp : X.Pure (n+1)) (hc : ∀ i, f.col i ∈ cycles g R.reg (X.deg i))
    {x : X.idx → B} (hx : x ∈ rows M X a) :
    f.act B x ∈ trivialCycles g M a := by
  have he : f.act B x = ∑ i, (fun j => f.col i j • x i) := by
    funext j
    rw [Finset.sum_apply,f.apply]
  rw [he]
  refine Submodule.sum_mem _ fun i _ => Basic.mem (Basic.coeff ?_ (rows_iff.mp hx i) ?_)
  · rw [map_sub,hp i];omega
  · rw [sub_sub_cancel]
    exact hc i

theorem Onto.lower (hp : Onto M N p) (hc : ∀ i, f.col i ∈ cycles g R.reg (X.deg i))
    {y : X.idx → C} (hy : y ∈ trivialCycles f N a) :
    ∃ x ∈ rows M X a, p ∘ x = y ∧ f.act B x ∈ trivialCycles g (kpart M p) a := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0,Submodule.zero_mem _,funext fun _ => map_zero p,
      by rw [map_zero];exact Submodule.zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,rfl,h₁⟩ := hx
    obtain ⟨y,hy,rfl,h₂⟩ := hy
    exact ⟨x+y,Submodule.add_mem _ hx hy,funext fun _ => map_add p _ _,
      by rw [map_add];exact Submodule.add_mem _ h₁ h₂⟩
  | smul c _ _ hx =>
    obtain ⟨x,hx,rfl,h⟩ := hx
    exact ⟨c • x,Submodule.smul_mem _ _ hx,funext fun _ => (p.restrictScalars K).map_smul c _,
      by rw [show f.act B (c • x) = c • f.act B x from ((f.act B).restrictScalars K).map_smul _ _]
         exact Submodule.smul_mem _ _ h⟩
  | mem y hy =>
    change Basic f N a y at hy
    cases hy with
    | @low b c z hb hu hz =>
      obtain ⟨hr,he⟩ := cycles_iff.mp hz
      obtain ⟨x,hx,rfl⟩ := hp.rows_lift hr
      refine ⟨c • x,?_,funext fun _ => p.map_smul _ _,?_⟩
      · simpa only [sub_add_cancel] using rows_smul hu hx
      · rw [map_smul]
        exact (Basic.low hb hu (Onto.connect hx hc he)).mem
    | @coeff b v z hb hv hz =>
      obtain ⟨x,hx,rfl⟩ := hp.lift hv
      refine ⟨fun i => z i • x,rows_iff.mpr fun i => ?_,funext fun _ => p.map_smul _ _,?_⟩
      · exact M.mul_at (rows_iff.mp (cycles_iff.mp hz).1 i) hx (by abel)
      · rw [f.tensor,(cycles_iff.mp hz).2]
        have he : (fun j => (0 : Y.idx → A) j • x) = 0 := funext fun _ => zero_smul _ _
        rw [he];exact Submodule.zero_mem _

end
end PhaseTwo.Manuscript.Koszul
