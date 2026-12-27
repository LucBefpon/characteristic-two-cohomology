import PhaseTwo.ManuscriptEarlyKoszulNull
import PhaseTwo.ManuscriptEarlyKoszulGenerated

/-! # Filling decomposable cycles at the next stage -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

theorem Leads.active (hf : Leads n f g) (hg : Stage R n g) (ha : 0 < size a)
    {y : Y.idx → A} (hy : y ∈ cycles g R.reg a) :
    ∃ x ∈ rows R.reg X a, f.act A x = y := by
  rcases lt_or_ge (n:ℤ) (size a) with h|h
  · exact hf a h y hy
  · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans (hg.small (by omega) hy h).symm⟩

theorem Leads.fill (hf : Leads n f g) (hg : Stage R n g)
    {y : Y.idx → B} (hy : y ∈ trivialCycles g M a) :
    ∃ x ∈ rows M X a, f.act B x = y := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact ⟨x+y,Submodule.add_mem _ hx hy,map_add _ _ _⟩
  | smul c _ _ hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨c • x,Submodule.smul_mem _ _ hx,((f.act B).restrictScalars K).map_smul c x⟩
  | mem z hz =>
    change Basic g M a z at hz
    cases hz with
    | @low b u v hb hu hv =>
      simpa only [add_sub_cancel] using Leads.positive hu (by rw [map_sub];omega) hg hf hv
    | @coeff b v z hb hv hz =>
      obtain ⟨x,hx,rfl⟩ := hf.active hg (by rw [map_sub];omega) hz
      refine ⟨fun i => x i • v,rows_iff.mpr fun i => ?_,f.tensor x v⟩
      exact M.mul_at (rows_iff.mp hx i) hv (by abel)

theorem Leads.solve (hf : Leads n f g) (hg : Stage R n g)
    (h : At g M n r) (ha : (n:ℤ)+r < size a)
    {y : Y.idx → B} (hy : y ∈ cycles g M a) :
    ∃ x ∈ rows M X a, f.act B x = y :=
  hf.fill hg (h a ha hy)

end
end PhaseTwo.Manuscript.Koszul
