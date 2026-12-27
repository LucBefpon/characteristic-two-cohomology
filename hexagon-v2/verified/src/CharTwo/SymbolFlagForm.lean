import CharTwo.SymbolMultilinear
import CharTwo.SymbolSolvableFlag

/-!
# Multilinear coordinates for complete flags

Take one alternating block of each size from one through n.
In a nonzero tensor the derivatives in each block are independent
at every tuple where the tensor is nonzero. The compatibility
condition says that their joint kernel kills every slot in that
block and all preceding blocks, for all tuples. These kernels
therefore form a complete descending flag.
-/
namespace CharTwo.Projective
open Symbol Function
noncomputable section
set_option autoImplicit false

abbrev Slots (n : ℕ) := Σ k : Fin n, Fin (k.val+1)
abbrev FlagForm (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :=
  Form K V (Slots n)

namespace FlagForm
variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V] [Group H] {n : ℕ}
    {y : FlagForm K V n}

def Alt (y : FlagForm K V n) : Prop :=
  ∀ (x : Slots n → V) (k : Fin n) (i j : Fin (k.val+1)), i ≠ j →
    x ⟨k,i⟩ = x ⟨k,j⟩ → y x = 0

def flag (y : FlagForm K V n) (m : ℕ) : Submodule K V where
  carrier := {v | ∀ i : Slots n, i.fst.val < m → ∀ x : Slots n → V, y (update x i v) = 0}
  zero_mem' i _ x := map_zero (y.toLinearMap x i)
  add_mem' := by
    intro u v hu hv i hi x
    rw [y.map_update_add,hu i hi,hv i hi,zero_add]
  smul_mem' := by
    intro c v hv i hi x
    rw [y.map_update_smul,hv i hi,smul_zero]

def block (y : FlagForm K V n) (x : Slots n → V) (k : Fin n) :
    V →ₗ[K] Fin (k.val+1) → K :=
  LinearMap.pi fun j => y.toLinearMap x ⟨k,j⟩

theorem block_apply (y : FlagForm K V n) (x : Slots n → V) (k : Fin n)
    (v : V) (j : Fin (k.val+1)) : block y x k v j = y (update x ⟨k,j⟩ v) := rfl

theorem Alt.slot (ha : Alt y) (x : Slots n → V) (k : Fin n)
    (i j : Fin (k.val+1)) :
    block y x k (x ⟨k,i⟩) j = if j = i then y x else 0 := by
  rw [block_apply]
  split
  · subst j
    rw [update_eq_self]
  · rename_i h
    have hn : (⟨k,i⟩ : Slots n) ≠ ⟨k,j⟩ := fun he => h (eq_of_heq (Sigma.mk.inj he).2).symm
    apply ha _ k j i h
    rw [update_self,update_of_ne hn]

def combine (x : Slots n → V) (k : Fin n) (u : Fin (k.val+1) → K) : V :=
  ∑ i, u i • x ⟨k,i⟩

theorem Alt.combine (ha : Alt y) (x : Slots n → V) (k : Fin n) (u : Fin (k.val+1) → K) :
    block y x k (FlagForm.combine x k u) = y x • u := by
  rw [FlagForm.combine,map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,ha.slot,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_comm]

theorem Alt.onto (ha : Alt y) {x : Slots n → V} (hx : y x ≠ 0) (k : Fin n) :
    Function.Surjective (block y x k) := fun u =>
  ⟨FlagForm.combine x k ((y x)⁻¹ • u),by rw [ha.combine,smul_inv_smul₀ hx]⟩

structure Coherent (y : FlagForm K V n) : Prop where
  alt : Alt y
  compatible : ∀ (k : Fin n) (x : Slots n → V), y x ≠ 0 →
    LinearMap.ker (block y x k) ≤ flag y (k.val+1)

theorem descending (y : FlagForm K V n) : Antitone (flag y) :=
  fun _ _ h _ hv i hi => hv i (hi.trans_le h)

theorem first (y : FlagForm K V n) : flag y 0 = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ _ hi => (Nat.not_lt_zero _ hi).elim

theorem Coherent.ker (h : Coherent y) (k : Fin n) {x : Slots n → V} (hx : y x ≠ 0) :
    LinearMap.ker (block y x k) = flag y (k.val+1) := by
  apply le_antisymm (h.compatible k x hx)
  intro v hv
  apply LinearMap.mem_ker.mpr
  funext j
  exact hv ⟨k,j⟩ (Nat.lt_succ_self _) x

theorem exists_tuple (hy : y ≠ 0) : ∃ x : Slots n → V, y x ≠ 0 := by
  by_contra! h
  exact hy (MultilinearMap.ext h)

variable [Module.Finite K V]

theorem Alt.rank (ha : Alt y) {x : Slots n → V} (hx : y x ≠ 0) (k : Fin n) :
    Module.finrank K (LinearMap.ker (block y x k)) + (k.val+1) = Module.finrank K V := by
  have he := LinearMap.finrank_range_add_finrank_ker (block y x k)
  rwa [LinearMap.range_eq_top.mpr (ha.onto hx k),finrank_top,Module.finrank_pi,
    Fintype.card_fin,add_comm] at he

theorem Coherent.rank (h : Coherent y) (hy : y ≠ 0) (hn : Module.finrank K V = n)
    (i : ℕ) (hi : i ≤ n) : Module.finrank K (flag y i) + i = n := by
  cases i with
  | zero => rw [first,finrank_top,hn,add_zero]
  | succ i =>
    obtain ⟨x,hx⟩ := exists_tuple hy
    let k : Fin n := ⟨i,hi⟩
    have he := h.alt.rank hx k
    rw [h.ker k hx,hn] at he
    exact he

end FlagForm
end
end CharTwo.Projective
