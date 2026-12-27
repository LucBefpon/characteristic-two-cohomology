import CharTwo.SymbolFlagLocus

/-!
# Determinants for the standard complete flag

The product of the leading minors on disjoint blocks is a nonzero
multilinear form. The row formulas for determinants prove
multilinearity over every field.
-/
namespace CharTwo.Projective.FlagForm
open Symbol Function
noncomputable section
set_option autoImplicit false

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Module.Basis (Fin n) K V)

def leading (k : Fin n) : V →ₗ[K] Fin (k.val+1) → K :=
  LinearMap.pi fun j => b.coord (Fin.castLE k.isLt j)

def table (x : Slots n → V) (k : Fin n) : Matrix (Fin (k.val+1)) (Fin (k.val+1)) K :=
  Matrix.of fun i => leading b k (x ⟨k,i⟩)

def detProduct (x : Slots n → V) : K := ∏ k, (table b x k).det

theorem product_update [DecidableEq (Slots n)] (x : Slots n → V) (k : Fin n)
    (i : Fin (k.val+1)) (v : V) :
    detProduct b (update x ⟨k,i⟩ v) =
      ((table b x k).updateRow i (leading b k v)).det *
      ∏ j ∈ Finset.univ.erase k, (table b x j).det := by
  have he : table b (update x ⟨k,i⟩ v) k = (table b x k).updateRow i (leading b k v) := by
    ext j l
    by_cases hj : j = i
    · subst j
      rw [Matrix.updateRow_self,table,Matrix.of_apply,update_self]
    · have hn : (⟨k,j⟩ : Slots n) ≠ ⟨k,i⟩ := fun h => hj (eq_of_heq (Sigma.mk.inj h).2)
      rw [Matrix.updateRow_ne hj,table,Matrix.of_apply,update_of_ne hn]
      rfl
  rw [detProduct,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),he]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  apply congrArg Matrix.det
  ext r s
  have hn : (⟨j,r⟩ : Slots n) ≠ ⟨k,i⟩ := fun h =>
    (Finset.mem_erase.mp hj).1 (Sigma.mk.inj h).1
  rw [table,Matrix.of_apply,update_of_ne hn]
  rfl

def standard : FlagForm K V n where
  toFun := detProduct b
  map_update_add' := by
    rintro _ x ⟨k,i⟩ v w
    rw [product_update,product_update,product_update,map_add,Matrix.det_updateRow_add,add_mul]
  map_update_smul' := by
    rintro _ x ⟨k,i⟩ c v
    rw [product_update,product_update,map_smul,Matrix.det_updateRow_smul,mul_assoc]
    rfl

def basisTuple (i : Slots n) : V := b (Fin.castLE i.fst.isLt i.snd)

theorem table_one (k : Fin n) : table b (basisTuple b) k = 1 := by
  ext i j
  change b.repr (b (Fin.castLE k.isLt i)) (Fin.castLE k.isLt j) = _
  rw [b.repr_self_apply,Matrix.one_apply]
  simp only [(Fin.castLE_injective k.isLt).eq_iff]

theorem standard_eval : standard b (basisTuple b) = 1 := by
  change detProduct b (basisTuple b) = 1
  simp only [detProduct,table_one,Matrix.det_one,Finset.prod_const_one]

theorem standard_ne : standard b ≠ 0 := by
  intro he
  have hh := standard_eval b
  rw [he] at hh
  exact zero_ne_one hh

theorem standard_alt : Alt (standard b) := by
  intro x k i j hn he
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  apply Matrix.det_zero_of_row_eq hn
  change leading b k (x ⟨k,i⟩) = leading b k (x ⟨k,j⟩)
  rw [he]

theorem standard_row (x : Slots n → V) (k : Fin n) (i : Fin (k.val+1)) {v : V}
    (hv : leading b k v = 0) : standard b (update x ⟨k,i⟩ v) = 0 := by
  change detProduct b _ = 0
  rw [product_update,hv,← zero_smul K (0 : Fin (k.val+1) → K),
    Matrix.det_updateRow_smul,zero_mul,zero_mul]

end
end CharTwo.Projective.FlagForm
