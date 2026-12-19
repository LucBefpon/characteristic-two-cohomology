import CharTwo.BarResolutionDifferential

/-!
# Splitting the augmented injective resolution

The extra degeneracy feeds the augmentation-reduced algebra argument
into the last cochain slot and replaces the algebra argument by one.
It contracts all positive degrees. In degree zero the one remaining
summand is the trivial module.
-/
namespace CharTwo.Bar.Resolution
noncomputable section
open Cochain

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- The augmentation-reduced part, as a vector in the augmentation ideal. -/
def reduced : A →ₗ[K] V ε where
  toFun a := ⟨a - algebraMap K A (ε a), by simp⟩
  map_add' a b := Subtype.ext (by
    change a + b - algebraMap K A (ε (a+b)) = (a - algebraMap K A (ε a)) + (b - algebraMap K A (ε b))
    rw [map_add, map_add, add_sub_add_comm])
  map_smul' c a := Subtype.ext (by
    change c • a - algebraMap K A (ε (c • a)) = c • (a - algebraMap K A (ε a))
    rw [map_smul, smul_sub, smul_eq_mul, map_mul, Algebra.smul_def c (algebraMap K A _)])

@[simp] theorem reduced_val (a : A) : (reduced ε a).val = a - algebraMap K A (ε a) := rfl

theorem reduced_act (a : A) (y : V ε) :
    reduced ε (y.val * a) = y * reduced ε a + ε a • y := by
  apply Subtype.ext
  change y.val * a - algebraMap K A (ε (y.val * a)) =
    y.val * (a - algebraMap K A (ε a)) + ε a • y.val
  rw [map_mul, show ε y.val = 0 from y.property, zero_mul, map_zero, sub_zero,
    mul_sub, ← Algebra.commutes, ← Algebra.smul_def, sub_add_cancel]

theorem reduced_eval (x : I ε) (a : A) : x (reduced ε a).val = x a - ε a • x 1 := by
  rw [reduced_val, Algebra.algebraMap_eq_smul_one]
  exact (map_sub x.lin _ _).trans (congrArg (x.lin a - ·) (map_smul x.lin (ε a) 1))

/-- The invariant coinduced vector attached to a normalized cochain. -/
def embed : C ε →ₗ[K] I ε where
  toFun f := Coind.ofLin (ε.toLinearMap.smulRight f)
  map_add' f g := Coind.ext fun a => smul_add (ε a) f g
  map_smul' c f := Coind.ext fun a => smul_comm (ε a) c f

@[simp] theorem embed_apply (f : C ε) (a : A) : embed ε f a = ε a • f := rfl

@[simp] theorem embed_one_apply (f : C ε) : embed ε f 1 = f := by rw [embed_apply, map_one, one_smul]

theorem embed_injective : Function.Injective (embed ε) :=
  Function.LeftInverse.injective (g := fun x : I ε => x 1) (embed_one_apply ε)

theorem embed_act (a : A) (f : C ε) : a • embed ε f = ε a • embed ε f := by
  apply Coind.ext
  intro u
  rw [Coind.act_apply, embed_apply, map_mul, Coind.smul_apply, embed_apply,
    mul_comm, mul_smul]

theorem embed_mem {f : C ε} {n : ℕ} (hf : f ∈ piece K (V ε) n) : embed ε f ∈ term ε n :=
  fun a => (piece K (V ε) n).smul_mem (ε a) hf

theorem invariant_iff (x : I ε) :
    (∀ a : A, a • x = ε a • x) ↔ x = embed ε (x 1) := by
  constructor
  · intro h
    apply Coind.ext
    intro a
    have he := congrArg (fun y : I ε => y 1) (h a)
    simpa only [Coind.act_apply, one_mul, Coind.smul_apply, embed_apply] using he
  · intro h a
    rw [h, embed_act]

/-- Image of the scalar one in the degree-zero term. -/
def η : I ε := embed ε 1

@[simp] theorem η_apply (a : A) : η ε a = ε a • (1 : C ε) := rfl

@[simp] theorem η_one : η ε 1 = 1 := embed_one_apply ε 1

@[simp] theorem η_act (a : A) : a • η ε = ε a • η ε := embed_act ε a 1

theorem η_mem : η ε ∈ term ε 0 := embed_mem ε one_mem_piece

/-- The contracting homotopy is linear over the field. -/
def contract : I ε →ₗ[K] I ε where
  toFun x := Coind.ofLin {
    toFun a := lastSlot (reduced ε a) (x 1)
    map_add' a b := by rw [map_add, lastSlot_add]
    map_smul' c a := by rw [map_smul, lastSlot_smul]; rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem contract_apply (x : I ε) (a : A) :
    contract ε x a = lastSlot (reduced ε a) (x 1) := rfl

theorem contract_mem {n : ℕ} {x : I ε} (hx : x ∈ term ε (n+1)) :
    contract ε x ∈ term ε n := fun a => lastSlot_mem (mem_term ε |>.mp hx 1) (reduced ε a)

theorem contract_zero {x : I ε} (hx : x ∈ term ε 0) : contract ε x = 0 :=
  Coind.ext (fun a => lastSlot_of_zero (mem_term ε |>.mp hx 1) (reduced ε a))

@[simp] theorem contract_η : contract ε (η ε) = 0 := contract_zero ε (η_mem ε)

theorem contract_atMost {n : ℕ} {x : I ε} (hx : AtMost ε x (n+1)) :
    AtMost ε (contract ε x) n := fun a l hl => hx 1 (l ++ [reduced ε a]) (by simpa using hl)

variable [Module.Finite K A]

theorem δ_embed (f : C ε) : δ ε (embed ε f) = embed ε (d K (V ε) f) := by
  apply Coind.ext
  intro a
  rw [δ_apply, embed_apply, map_smul, embed_apply]
  suffices endValue ε (embed ε f) a = 0 by rw [this, add_zero]
  apply ext_last
  · rfl
  · intro y
    rw [lastSlot_endValue, embed_apply, map_mul, show ε y.val = 0 from y.property,
      zero_mul, zero_smul]
    rfl

@[simp] theorem δ_η : δ ε (η ε) = 0 := by rw [η, δ_embed, d_one, map_zero]

theorem δ_single (x : I ε) (a : A) (y : V ε) :
    δ ε x a [y] = x (y.val * a) [] := by
  simpa only [List.nil_append, d_single, zero_add] using δ_last ε x a [] y

variable [CharP K 2]

/-- Splitting of the augmented complex, also at the endpoint. -/
theorem contraction (x : I ε) :
    contract ε (δ ε x) + δ ε (contract ε x) = x - x 1 [] • η ε := by
  apply Coind.ext
  intro a
  apply Cochain.ext
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    simp only [Coind.add_apply, Cochain.add_apply, contract_apply, lastSlot_apply, List.nil_append,
      δ_single, mul_one, δ_nil, add_zero, Coind.sub_apply,
      Cochain.sub_apply, Coind.smul_apply, Cochain.smul_apply, η_apply, Cochain.one_apply,
      Raw.unit_nil, smul_eq_mul, reduced_eval]
    rw [mul_comm]
  | append_singleton l y _ =>
    rw [Coind.add_apply, Cochain.add_apply, contract_apply, lastSlot_apply, δ_last,
      d_append_two, mul_one, reduced_eval, Cochain.sub_apply, Cochain.smul_apply, δ_last,
      contract_apply, contract_apply, lastSlot_apply, reduced_act]
    have hs := (x 1).multi l []
    have hx : x 1 (l ++ [y * reduced ε a + ε a • y]) =
        x 1 (l ++ [y * reduced ε a]) + ε a • x 1 (l ++ [y]) :=
      (hs.map_add _ _).trans (congrArg (_ + ·) (hs.map_smul _ _))
    rw [hx, Coind.sub_apply, Cochain.sub_apply, Coind.smul_apply, Cochain.smul_apply, η_apply,
      Cochain.smul_apply, Cochain.one_apply]
    have hu : Raw.unit (l ++ [y]) = (0 : K) := by cases l <;> rfl
    rw [hu, smul_zero, smul_zero, sub_zero, CharTwo.sub_eq_add]
    generalize d K (V ε) (lastSlot (reduced ε a) (x 1)) (l ++ [y]) = u
    generalize x 1 (l ++ [y * reduced ε a]) = t
    generalize x a (l ++ [y]) = b
    generalize ε a • x 1 (l ++ [y]) = c
    calc
      _ = b + ((u + u) + ((t + t) + (c + c))) := by ring
      _ = b := by simp [CharTwo.add_self_eq_zero]

end
end CharTwo.Bar.Resolution
