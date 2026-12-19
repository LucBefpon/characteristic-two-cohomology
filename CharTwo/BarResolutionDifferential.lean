import CharTwo.BarResolutionTerm

/-!
# The normalized injective bar differential

A coinduced cochain is evaluated on a word of augmentation-ideal
letters and a final arbitrary algebra argument. In addition to the
internal merges, the differential multiplies the final letter into the
algebra argument. This is the extra face absent from trivial-coefficient
cochains.
-/
namespace CharTwo.Bar.Resolution
noncomputable section
open Cochain

variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- The last face, before bundling the result as a coinduced cochain. -/
def endpoint (x : I ε) (a : A) (l : List (V ε)) : K :=
  match l.reverse with
  | [] => 0
  | y :: r => x (y.val * a) r.reverse

@[simp] theorem endpoint_nil (x : I ε) (a : A) : endpoint ε x a [] = 0 := rfl

@[simp] theorem endpoint_last (x : I ε) (a : A) (l : List (V ε)) (y : V ε) :
    endpoint ε x a (l ++ [y]) = x (y.val * a) l := by simp [endpoint]

theorem endpoint_multi (x : I ε) (a : A) : Raw.Multi (endpoint ε x a) := by
  intro l r
  induction r using List.reverseRecOn with
  | nil =>
    constructor
    · intro y z
      simp only [endpoint_last]
      change x.lin ((y.val + z.val) * a) l = _
      rw [add_mul, map_add]
      rfl
    · intro c y
      simp only [endpoint_last]
      change x.lin ((c • y.val) * a) l = _
      rw [smul_mul_assoc, map_smul]
      rfl
  | append_singleton r z _ =>
    have he (y : V ε) : endpoint ε x a (l ++ y :: (r ++ [z])) =
        x (z.val * a) (l ++ y :: r) := by
      rw [← endpoint_last, List.append_assoc, List.cons_append]
    simp only [he]
    exact (x (z.val * a)).multi l r

variable [Module.Finite K A]

def endValue (x : I ε) (a : A) : C ε :=
  ⟨endpoint ε x a, endpoint_multi ε x a, by
    obtain ⟨n, hn⟩ := bounded ε x
    refine ⟨n+1, ?_⟩
    intro l
    induction l using List.reverseRecOn with
    | nil => intro; rfl
    | append_singleton l y _ =>
      intro hl
      rw [endpoint_last]
      exact hn _ _ (by simpa using hl)⟩

@[simp] theorem endValue_nil (x : I ε) (a : A) : endValue ε x a [] = 0 := rfl

@[simp] theorem endValue_last (x : I ε) (a : A) (l : List (V ε)) (y : V ε) :
    endValue ε x a (l ++ [y]) = x (y.val * a) l := endpoint_last _ _ _ _ _

@[simp] theorem lastSlot_endValue (x : I ε) (a : A) (y : V ε) :
    lastSlot y (endValue ε x a) = x (y.val * a) := Cochain.ext fun _ => endpoint_last _ _ _ _ _

def lastFace : Module.End A (I ε) where
  toFun x := Coind.ofLin {
    toFun a := endValue ε x a
    map_add' a b := by
      apply ext_last
      · simp
      · intro y
        change lastSlot y _ = lastSlot y (endValue ε x a) + lastSlot y (endValue ε x b)
        rw [lastSlot_endValue, lastSlot_endValue, lastSlot_endValue, mul_add]
        exact map_add x.lin _ _
    map_smul' c a := by
      apply ext_last
      · simp
      · intro y
        change lastSlot y _ = c • lastSlot y (endValue ε x a)
        rw [lastSlot_endValue, lastSlot_endValue, mul_smul_comm]
        exact map_smul x.lin _ _ }
  map_add' x y := by
    apply Coind.ext
    intro a
    change endValue ε (x + y) a = endValue ε x a + endValue ε y a
    apply ext_last
    · simp
    · intro z
      change lastSlot z _ = lastSlot z (endValue ε x a) + lastSlot z (endValue ε y a)
      rw [lastSlot_endValue, lastSlot_endValue, lastSlot_endValue]
      rfl
  map_smul' b x := by
    apply Coind.ext
    intro a
    change endValue ε (b • x) a = endValue ε x (a * b)
    apply ext_last
    · rfl
    · intro y
      rw [lastSlot_endValue, lastSlot_endValue, Coind.act_apply, mul_assoc]

/-- Differential of the injective resolution, before taking invariants. -/
def δ : Module.End A (I ε) := Coind.post A (d K (V ε)) + lastFace ε

theorem δ_apply (x : I ε) (a : A) :
    δ ε x a = d K (V ε) (x a) + endValue ε x a := rfl

@[simp] theorem δ_nil (x : I ε) (a : A) : δ ε x a [] = 0 := by simp [δ_apply]

theorem δ_last (x : I ε) (a : A) (l : List (V ε)) (y : V ε) :
    δ ε x a (l ++ [y]) = d K (V ε) (x a) (l ++ [y]) + x (y.val * a) l := by
  rw [δ_apply, Cochain.add_apply, endValue_last]

theorem δ_mem {n : ℕ} {x : I ε} (hx : x ∈ term ε n) : δ ε x ∈ term ε (n+1) := by
  intro a
  rw [δ_apply]
  apply Submodule.add_mem _ (d_mem_piece (mem_term ε |>.mp hx a))
  intro l
  induction l using List.reverseRecOn with
  | nil => intro; rfl
  | append_singleton l y _ =>
    intro hl
    rw [endValue_last]
    exact mem_piece.mp (mem_term ε |>.mp hx _) _ (by simpa using hl)

theorem d_endValue (x : I ε) (a : A) :
    d K (V ε) (endValue ε x a) = endValue ε (δ ε x) a := by
  apply Cochain.ext
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l y _ =>
    rw [endValue_last]
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l z _ =>
      rw [d_append_two, lastSlot_endValue, endValue_last, δ_last]
      change _ + x ((z.val * y.val) * a) l = _
      rw [mul_assoc]

variable [CharP K 2]

theorem add_self {M : Type} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  calc
    _ = ((1 : K) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_smul]

@[simp] theorem δ_sq (x : I ε) : δ ε (δ ε x) = 0 := by
  apply Coind.ext
  intro a
  rw [δ_apply, δ_apply, map_add, d_sq, zero_add, d_endValue]
  exact add_self (K := K) _

end
end CharTwo.Bar.Resolution
