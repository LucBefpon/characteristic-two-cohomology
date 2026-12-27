import PhaseTwo.ManuscriptEarlyKoszulSlots

/-! # Multigraded matrices and their action on modules -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]

structure Arrow (R : RingParts K A I) (X Y : Slots I) where
  col : X.idx → Y.idx → A
  mem (i : X.idx) : col i ∈ rows R.reg Y (X.deg i)

variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] 
variable {C : Type} [AddCommGroup C] [Module K C] [Module A C] 

namespace Arrow
variable (f : Arrow R X Y)

def act (B : Type) [AddCommGroup B] [Module A B] : (X.idx → B) →ₗ[A] (Y.idx → B) where
  toFun x := fun j => ∑ i, f.col i j • x i
  map_add' x y := by ext j; simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' u x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,smul_comm u]

omit [Module K B] in
theorem apply (x : X.idx → B) (j : Y.idx) :
    f.act B x j = ∑ i, f.col i j • x i := rfl

omit [Module K B] in
theorem single (i : X.idx) (x : B) (j : Y.idx) :
    f.act B (Pi.single i x) j = f.col i j • x := by
  rw [f.apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  exact fun k _ hk => by rw [Pi.single_eq_of_ne hk,smul_zero]

theorem basis (i : X.idx) : f.act A (Pi.single i 1) = f.col i := by
  funext j
  rw [f.single,smul_eq_mul,mul_one]

theorem entry (i : X.idx) (j : Y.idx) : f.col i j ∈ R (X.deg i - Y.deg j) :=
  rows_iff.mp (f.mem i) j

theorem graded {M : Parts R B} {x : X.idx → B} (hx : x ∈ rows M X a) :
    f.act B x ∈ rows M Y a := by
  refine rows_iff.mpr fun j => Submodule.sum_mem _ fun i _ => ?_
  exact M.mul_at (f.entry i j) (rows_iff.mp hx i) (by abel)

omit [Module K B] [Module K C] in
theorem natural (g : B →ₗ[A] C) (x : X.idx → B) :
    f.act C (g ∘ x) = g ∘ (f.act B x) := by
  funext j
  simp only [apply,Function.comp_apply,map_sum,map_smul]

omit [Module K B] in
theorem tensor (x : X.idx → A) (v : B) :
    f.act B (fun i => x i • v) = fun j => f.act A x j • v := by
  funext j
  simp only [apply,Finset.sum_smul,smul_eq_mul,mul_smul]

def zero (R : RingParts K A I) (X Y : Slots I) : Arrow R X Y :=
  ⟨fun _ => 0,fun _ => Submodule.zero_mem _⟩

omit [Module K B] in
theorem zero_apply (x : X.idx → B) : (zero R X Y).act B x = 0 := by
  funext i
  simp [apply,zero]

end Arrow

end
end PhaseTwo.Manuscript.Koszul
