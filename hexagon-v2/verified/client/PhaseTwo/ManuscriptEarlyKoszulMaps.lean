import PhaseTwo.ManuscriptEarlyKoszulShift

/-! # Passage to graded summands -/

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

def Maps (M : Parts R B) (N : Parts R C) (p : B →ₗ[A] C) : Prop :=
  ∀ ⦃a⦄ ⦃x⦄, x ∈ M a → p x ∈ N a

omit [Fintype I] in
theorem Maps.cycle (hp : Maps M N p) {x : X.idx → B} (hx : x ∈ cycles f M a) :
    p ∘ x ∈ cycles f N a := by
  obtain ⟨h,h'⟩ := cycles_iff.mp hx
  refine cycles_iff.mpr ⟨rows_iff.mpr fun i => hp (rows_iff.mp h i),?_⟩
  rw [f.natural,h']
  exact funext fun _ => map_zero p

theorem Maps.trivial (hp : Maps M N p) {x : X.idx → B} (hx : x ∈ trivialCycles f M a) :
    p ∘ x ∈ trivialCycles f N a := by
  induction hx using Submodule.span_induction with
  | zero =>
    rw [show p ∘ (0 : X.idx → B) = 0 from funext fun _ => map_zero p]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : p ∘ (x+y) = p ∘ x + p ∘ y := funext fun _ => map_add p _ _
    rw [he];exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have he : p ∘ (c • x) = c • (p ∘ x) := funext fun _ => (p.restrictScalars K).map_smul c _
    rw [he];exact Submodule.smul_mem _ _ hx
  | mem y hy =>
    change Basic f M a y at hy
    cases hy with
    | @low b c x hb hc hx =>
      have he : p ∘ (c • x) = c • (p ∘ x) := funext fun _ => p.map_smul c _
      rw [he];exact (Basic.low hb hc (hp.cycle hx)).mem
    | @coeff b v y hb hv hy =>
      have he : p ∘ (fun i => y i • v) = fun i => y i • p v := funext fun _ => p.map_smul _ _
      rw [he];exact (Basic.coeff hb (hp hv) hy).mem

theorem Linear.retract (h : Linear M n r) (hp : Maps M N p) {q : C →ₗ[A] B} (hq : Maps N M q)
    (he : ∀ a, ∀ v ∈ N a, p (q v) = v) : Linear N n r := by
  intro j hj X Y f hf a ha y hy
  have hu := hp.trivial (h j hj f hf a ha (hq.cycle hy))
  have h₁ : p ∘ (q ∘ y) = y := funext fun i => he _ _ (rows_iff.mp (cycles_iff.mp hy).1 i)
  rwa [h₁] at hu

end
end PhaseTwo.Manuscript.Koszul
