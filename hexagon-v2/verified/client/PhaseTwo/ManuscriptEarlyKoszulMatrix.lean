import PhaseTwo.ManuscriptEarlyKoszulStage

/-! # Composition and scalar extension of a matrix of sections -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Type} [Fintype U] [Fintype V]
  {B : Type} [AddCommGroup B] [Module A B]

def action (h : U → V → A) (B : Type) [AddCommGroup B] [Module A B] :
    (U → B) →ₗ[A] (V → B) where
  toFun x := fun j => ∑ i, h i j • x i
  map_add' x y := by ext j; simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' u x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,smul_comm u]

omit [Fintype V] in
theorem action_apply (h : U → V → A) (x : U → B) (j : V) :
    action h B x j = ∑ i, h i j • x i := rfl

theorem action_comp (h : V → W → A) (t : U → V → A) (x : U → B) :
    action h B (action t B x) = action (fun i => action h A (t i)) B x := by
  funext k
  simp only [action_apply,Finset.smul_sum,Finset.sum_smul,smul_eq_mul,mul_smul]
  exact Finset.sum_comm

omit [Fintype V] in
theorem action_vec (L : (U → A) →ₗ[A] (V → A)) (x : U → A) :
    action (fun i => L (Pi.single i 1)) A x = L x := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : U → A) := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · intro j _ hj
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hj),smul_zero]
  conv_rhs => rw [hx,map_sum]
  funext j
  rw [action_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem action_homotopy (h : X.idx → Y.idx → A) (u : A)
    (l : Z.idx → Y.idx → A) (p : Y.idx → X.idx → A)
    (hp : ∀ i, action h A (p i) = u • Pi.single i 1 - action l A (g.col i))
    (x : Y.idx → B) :
    action h B (action p B x) = u • x - action l B (g.act B x) := by
  change action h B (action p B x) = u • x - action l B (action g.col B x)
  rw [action_comp,action_comp]
  funext j
  simp only [action_apply,hp,Pi.sub_apply,Pi.smul_apply,sub_smul,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,smul_eq_mul,mul_one]
  · intro i _ hi
    rw [Pi.single_eq_of_ne (Ne.symm hi),smul_zero,zero_smul]

theorem action_rows {B : Type} [AddCommGroup B] [Module K B] [Module A B]
    {M : Parts R B} {x : X.idx → B} {h : X.idx → Y.idx → A}
    (hh : ∀ i, h i ∈ rows R.reg Y (X.deg i+b)) (hx : x ∈ rows M X a) :
    action h B x ∈ rows M Y (a+b) := by
  refine rows_iff.mpr fun j => Submodule.sum_mem _ fun i _ => ?_
  exact M.mul_at (rows_iff.mp (hh i) j) (rows_iff.mp hx i) (by abel)

end
end PhaseTwo.Manuscript.Koszul
