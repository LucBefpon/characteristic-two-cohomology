import PhaseTwo.ManuscriptEarlyKoszulFill

/-! # Graded covers and their homogeneous kernels -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]
variable {C : Type} [AddCommGroup C] [Module K C] [Module A C] [IsScalarTower K A C]

variable {M : Parts R B} {N : Parts R C} {p : B →ₗ[A] C}

structure Onto (M : Parts R B) (N : Parts R C) (p : B →ₗ[A] C) : Prop where
  mem {a : D I} {x : B} : x ∈ M a → p x ∈ N a
  lift {a : D I} {y : C} : y ∈ N a → ∃ x ∈ M a, p x = y

def kpart (M : Parts R B) (p : B →ₗ[A] C) : Parts R B where
  part a := M a ⊓ LinearMap.ker (p.restrictScalars K)
  mul {a b u v} hu hv := by
    refine ⟨M.mul hu hv.1,?_⟩
    have h : p v = 0 := hv.2
    change p (u • v) = 0
    rw [map_smul,h,smul_zero]
  pos hx hn := M.pos hx.1 hn
  finite a := by
    let := M.finite a
    exact Module.Finite.of_injective (Submodule.inclusion
      (show M a ⊓ LinearMap.ker (p.restrictScalars K) ≤ M a from inf_le_left))
      (Submodule.inclusion_injective _)

theorem kpart_iff {v : B} : v ∈ kpart M p a ↔ v ∈ M a ∧ p v = 0 := Iff.rfl

theorem krows_iff {x : X.idx → B} : x ∈ rows (kpart M p) X a ↔
    x ∈ rows M X a ∧ p ∘ x = 0 :=
  ⟨fun h => ⟨rows_iff.mpr fun i => (kpart_iff.mp (rows_iff.mp h i)).1,
    funext fun i => (kpart_iff.mp (rows_iff.mp h i)).2⟩,fun h =>
    rows_iff.mpr fun i => kpart_iff.mpr ⟨rows_iff.mp h.1 i,congrFun h.2 i⟩⟩

omit [IsScalarTower K A B] [IsScalarTower K A C] in
theorem Onto.rows_mem (hp : Onto M N p) {x : X.idx → B} (hx : x ∈ rows M X a) :
    p ∘ x ∈ rows N X a :=
  rows_iff.mpr fun i => hp.mem (rows_iff.mp hx i)

omit [IsScalarTower K A B] [IsScalarTower K A C] in
theorem Onto.rows_lift (hp : Onto M N p) {y : X.idx → C} (hy : y ∈ rows N X a) :
    ∃ x ∈ rows M X a, p ∘ x = y := by
  choose x hx he using fun i => hp.lift (rows_iff.mp hy i)
  exact ⟨x,rows_iff.mpr hx,funext he⟩

theorem Onto.cycle (hp : Onto M N p) {x : X.idx → B} (hx : x ∈ cycles f M a) :
    p ∘ x ∈ cycles f N a := by
  obtain ⟨h,h'⟩ := cycles_iff.mp hx
  refine cycles_iff.mpr ⟨hp.rows_mem h,?_⟩
  rw [f.natural,h']
  exact funext fun _ => map_zero p

theorem Onto.trivial [Fintype I] (hp : Onto M N p) {x : X.idx → B} (hx : x ∈ trivialCycles f M a) :
    p ∘ x ∈ trivialCycles f N a := by
  induction hx using Submodule.span_induction with
  | zero => rw [show p ∘ (0 : X.idx → B) = 0 from funext fun _ => map_zero p];exact Submodule.zero_mem _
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
      rw [he];exact (Basic.coeff hb (hp.mem hv) hy).mem

end
end PhaseTwo.Manuscript.Koszul
