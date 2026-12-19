import CharTwo.BarNerveBasic

/-!
# The full bar differential in characteristic two
The outer faces are the cup products by the augmentation in degree one.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open Cochain
open Resolution (V reduced)
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- The degree-one augmentation. -/
def edge : Cochain K A := letter ε.toLinearMap

theorem edge_mem : edge ε ∈ piece K A 1 := letter_mem _

@[simp] theorem edge_nil : edge ε [] = 0 := rfl

@[simp] theorem edge_single (x : A) : edge ε [x] = ε x := rfl

@[simp] theorem edge_long (x y : A) (l : List A) : edge ε (x :: y :: l) = 0 := rfl

@[simp] theorem edge_mul_cons (f : Cochain K A) (x : A) (l : List A) :
    (edge ε * f) (x :: l) = ε x * f l := letter_mul_cons _ _ _ _

theorem shift_edge_mul (f : Cochain K A) (x : A) :
    shift x (edge ε * f) = ε x • f := Cochain.ext (edge_mul_cons ε f x)

theorem d_edge : d K A (edge ε) = edge ε * edge ε := by
  ext l
  by_cases h : l.length = 2
  · obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ := l <;> simp at h
    simp [d_cons]
  · exact (mem_piece.mp (d_mem_piece (edge_mem ε)) l h).trans
      (mem_piece.mp (mul_mem_piece (edge_mem ε) (edge_mem ε)) l h).symm

def delta : Module.End K (Cochain K A) where
  toFun f := d K A f + edge ε * f + f * edge ε
  map_add' f g := by rw [map_add, mul_add, add_mul]; ac_rfl
  map_smul' c f := by
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply]

theorem delta_apply (f : Cochain K A) : delta ε f = d K A f + edge ε * f + f * edge ε := rfl

@[simp] theorem delta_nil (f : Cochain K A) : delta ε f [] = 0 := by simp [delta_apply]

theorem delta_mem {n : ℕ} {f : Cochain K A} (h : f ∈ piece K A n) :
    delta ε f ∈ piece K A (n+1) :=
  (piece K A (n+1)).add_mem ((piece K A (n+1)).add_mem (d_mem_piece h)
    (by simpa only [add_comm 1 n] using mul_mem_piece (edge_mem ε) h))
      (mul_mem_piece h (edge_mem ε))

@[simp] theorem res_edge : res ε (edge ε) = 0 := by
  ext l
  obtain _ | ⟨x, _ | ⟨y, l⟩⟩ := l
  · rfl
  · exact x.prop
  · rfl

theorem res_delta (f : Cochain K A) : res ε (delta ε f) = d K (V ε) (res ε f) := by
  simp only [delta_apply, map_add, map_mul, res_edge, mul_zero, add_zero, zero_mul]
  exact (d_cochainMap (inclusion ε) f).symm

variable [CharP K 2]

theorem delta_mul (f g : Cochain K A) :
    delta ε (f * g) = delta ε f * g + f * delta ε g := by
  simp only [delta_apply, d_mul, mul_add, add_mul, mul_assoc]
  have h := Resolution.add_self (K := K) (f * (edge ε * g))
  conv_lhs => rw [← add_zero (_ + _), ← h]
  ext l
  simp only [Cochain.add_apply]
  ring

@[simp] theorem delta_one : delta ε 1 = 0 := by
  rw [delta_apply, d_one, mul_one, one_mul, zero_add, Resolution.add_self (K := K)]

@[simp] theorem delta_scalar (c : K) : delta ε (algebraMap K (Cochain K A) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, delta_one, smul_zero]

@[simp] theorem delta_sq (f : Cochain K A) : delta ε (delta ε f) = 0 := by
  simp only [delta_apply, map_add, d_mul, d_sq, d_edge, mul_assoc, zero_add]
  let z := edge ε * (edge ε * f) + edge ε * d K A f + d K A f * edge ε +
    f * (edge ε * edge ε) + edge ε * (f * edge ε)
  exact Eq.trans (b := z + z) (by unfold z; ext l; simp only [Cochain.add_apply]; ring) (Resolution.add_self (K := K) _)

@[simp] theorem delta_single (f : Cochain K A) (x : A) : delta ε f [x] = 0 := by
  simp only [delta_apply, Cochain.add_apply, d_cons, d_nil, Raw.prepend_nil, edge_mul_cons,
    mul_cons f, edge_single, mul_nil, edge_nil, mul_zero, add_zero, zero_add, mul_comm (f []),
    CharTwo.add_self_eq_zero]

theorem shift_one_delta (f : Cochain K A) :
    shift 1 (delta ε f) = delta ε (shift 1 f) + edge ε * shift 1 f := by
  ext l
  cases l with
  | nil => simp
  | cons y l =>
    simp only [shift_apply, delta_apply, Cochain.add_apply, d_cons f, edge_mul_cons, map_one,
      one_mul, mul_cons f, edge_long, mul_zero, zero_add, Raw.prepend_cons]
    have h (a b c : K) : a + b + b + c = a + c := by
      rw [add_assoc a b b, CharTwo.add_self_eq_zero, add_zero]
    rw [h, add_right_comm (_ + _) _ (ε y * f (1 :: l)), h]


end
end CharTwo.Bar.Nerve
