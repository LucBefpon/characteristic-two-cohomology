import CharTwo.BarResolution

/-!
# Endomorphisms of the injective resolution and the cup product

Left cup multiplication by a cochain lifts its map from the trivial
module to an endomorphism of the resolution. The lift is multiplicative
for composition and intertwines the two differentials.
-/
namespace CharTwo.Bar.Resolution
noncomputable section
open Cochain
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

abbrev E := Module.End A (I ε)

/-- A map of cohomological degree `q`. -/
def Raises (F : E ε) (q : ℕ) : Prop :=
  ∀ n, ∀ x ∈ term ε n, F x ∈ term ε (n + q)

/-- Evaluation on the trivial module followed by the coinduction
adjunction. -/
def base : E ε →ₗ[K] C ε where
  toFun F := F (η ε) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem base_apply (F : E ε) : base ε F = F (η ε) 1 := rfl

theorem value_η (F : E ε) : F (η ε) = embed ε (base ε F) := by
  apply (invariant_iff ε _).mp
  intro a
  rw [← map_smul, η_act, F.map_smul_of_tower]

theorem base_mem {q : ℕ} {F : E ε} (h : Raises ε F q) : base ε F ∈ piece K (V ε) q := by
  simpa only [zero_add, base_apply] using (mem_term ε).mp (h 0 _ (η_mem ε)) 1

/-- Left cup multiplication on the coinduced values. -/
def lift : C ε →ₐ[K] E ε where
  toFun f := Coind.post A (LinearMap.mulLeft K f)
  map_zero' := LinearMap.ext fun x => Coind.ext fun a => zero_mul (x a)
  map_add' f g := LinearMap.ext fun x => Coind.ext fun a => add_mul f g (x a)
  map_one' := LinearMap.ext fun x => Coind.ext fun a => one_mul (x a)
  map_mul' f g := LinearMap.ext fun x => Coind.ext fun a => mul_assoc f g (x a)
  commutes' c := LinearMap.ext fun x => Coind.ext fun a => (Algebra.smul_def c (x a)).symm

@[simp] theorem lift_apply (f : C ε) (x : I ε) (a : A) :
    lift ε f x a = f * x a := rfl

@[simp] theorem base_lift (f : C ε) : base ε (lift ε f) = f := by
  rw [base_apply, lift_apply, η_one, mul_one]

@[simp] theorem lift_η (f : C ε) : lift ε f (η ε) = embed ε f := by
  rw [value_η, base_lift]

theorem lift_degree {q : ℕ} {f : C ε} (hf : f ∈ piece K (V ε) q) :
    Raises ε (lift ε f) q := by
  intro n x hx a
  rw [lift_apply, Nat.add_comm]
  exact mul_mem_piece hf ((mem_term ε).mp hx a)

/-- Composing lifts and then restricting to the trivial module recovers
precisely the normalized cup product. -/
theorem restricted_composition (f g : C ε) (c : Ground ε) :
    (lift ε f * lift ε g) (start ε c).val = homEquiv ε (f * g) c := by
  rw [← map_mul, start_val, LinearMap.map_smul_of_tower, lift_η]
  rfl

variable [Module.Finite K A]

theorem endValue_lift (f : C ε) (x : I ε) (a : A) :
    endValue ε (lift ε f x) a = f * endValue ε x a := by
  apply ext_last
  · rw [endValue_nil, mul_nil, endValue_nil, mul_zero]
  · intro y
    rw [lastSlot_endValue, lift_apply, lastSlot_mul _ _ _ (endValue_nil ε x a), lastSlot_endValue]

/-- The endomorphism-complex differential. Characteristic two removes
all signs, including for the changes of degree. -/
def diff : E ε →ₗ[K] E ε where
  toFun F := δ ε * F + F * δ ε
  map_add' F G := by rw [mul_add, add_mul, add_add_add_comm]
  map_smul' c F := by rw [smul_mul_assoc, mul_smul_comm, ← smul_add]; rfl

theorem diff_apply (F : E ε) (x : I ε) : diff ε F x = δ ε (F x) + F (δ ε x) := rfl

@[simp] theorem base_diff (F : E ε) : base ε (diff ε F) = d K (V ε) (base ε F) := by
  rw [base_apply, diff_apply, δ_η, map_zero, add_zero, value_η ε F, δ_embed, embed_one_apply]

variable [CharP K 2]

@[simp] theorem diff_sq (F : E ε) : diff ε (diff ε F) = 0 := by
  apply LinearMap.ext
  intro x
  rw [diff_apply, diff_apply, diff_apply, map_add, δ_sq, δ_sq, map_zero,
    zero_add, add_zero, add_self (K := K)]
  rfl

theorem diff_mul (F G : E ε) :
    diff ε (F * G) = diff ε F * G + F * diff ε G := by
  apply LinearMap.ext
  intro x
  simp only [diff_apply, mul_apply_eq_comp, LinearMap.add_apply, map_add]
  rw [← add_assoc, add_assoc (δ ε (F (G x))), add_self (K := K), add_zero]

@[simp] theorem diff_one : diff ε 1 = 0 := by
  apply LinearMap.ext
  intro x
  exact add_self (K := K) (δ ε x)

@[simp] theorem diff_lift (f : C ε) : diff ε (lift ε f) = lift ε (d K (V ε) f) := by
  apply LinearMap.ext
  intro x
  apply Coind.ext
  intro a
  rw [diff_apply, Coind.add_apply, δ_apply, lift_apply, lift_apply, lift_apply, δ_apply,
    d_mul, endValue_lift, mul_add, add_assoc (d K (V ε) f * x a), add_assoc, add_self (K := K), add_zero]

/-- In characteristic two a cocycle in the endomorphism algebra is a
chain map. -/
theorem is_cycle (F : E ε) : diff ε F = 0 ↔ ∀ x, δ ε (F x) = F (δ ε x) := by
  constructor
  · intro h x
    have he := congrArg (fun T : E ε => T x) h
    change δ ε (F x) + F (δ ε x) = 0 at he
    exact add_right_cancel (he.trans (add_self (K := K) _).symm)
  · intro h
    apply LinearMap.ext
    intro x
    rw [diff_apply, h, add_self (K := K)]
    rfl

end
end CharTwo.Bar.Resolution
