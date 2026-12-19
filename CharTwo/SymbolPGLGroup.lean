import CharTwo.SymbolPGLHopf

/-! # The group law inherited by the quadratic coordinates -/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup Algebra.TensorProduct
open scoped TensorProduct

local notation "tmap" => Algebra.TensorProduct.map
variable (K : Type) [Field K]

abbrev left (i : I) (k : Fin 2) : I := (i.1,k)
abbrev right (i : I) (k : Fin 2) : I := (k,i.2)

theorem delta_entry (i : I) :
    (S K).Δ (x K i) =
    x K (left i 0) ⊗ₜ[K] x K (right i 0) + x K (left i 1) ⊗ₜ[K] x K (right i 1) := by
  rw [←(S K).universal_product,x,←SL2.points_entry,map_mul,SL2.mul_apply]
  change (x K (left i 0) ⊗ₜ[K] (1 : A K)) * (1 ⊗ₜ[K] x K (right i 0)) +
    (x K (left i 1) ⊗ₜ[K] (1 : A K)) * (1 ⊗ₜ[K] x K (right i 1)) = _
  rw [tmul_mul_tmul,tmul_mul_tmul,mul_one,mul_one,one_mul,one_mul]

def term (i j : I) (k l : Fin 2) : B K ⊗[K] B K :=
  q K (left i k) (left j l) ⊗ₜ[K] q K (right i k) (right j l)

def four (i j : I) : B K ⊗[K] B K :=
  (term K i j 0 0 + term K i j 0 1) + (term K i j 1 0 + term K i j 1 1)

theorem delta_four (i j : I) :
    (S K).Δ (incl K (q K i j)) = tmap (incl K) (incl K) (four K i j) := by
  rw [incl_q,map_mul,delta_entry,delta_entry,add_mul,mul_add,mul_add]
  simp only [four,term,map_add,map_tmul,incl_q,tmul_mul_tmul]

theorem delta_mem (z : B K) :
    (S K).Δ (incl K z) ∈ (tmap (incl K) (incl K)).range := by
  induction z using q_induction K with
  | gen i j => exact ⟨four K i j,(delta_four K i j).symm⟩
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add a b ha hb => rw [map_add,map_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b ha hb => rw [map_mul,map_mul]; exact Subalgebra.mul_mem _ ha hb

def tensorIncl := AlgEquiv.ofInjective (tmap (incl K) (incl K))
  (tensor_injective (incl_injective K) (incl_injective K))

def delta : B K →ₐ[K] B K ⊗[K] B K :=
  (tensorIncl K).symm.toAlgHom.comp (((S K).Δ.comp (incl K)).codRestrict _ (delta_mem K))

theorem incl_delta (z : B K) : (S K).Δ (incl K z) = tmap (incl K) (incl K) (delta K z) :=
  congrArg Subtype.val ((tensorIncl K).apply_symm_apply ⟨_,delta_mem K z⟩).symm

def flip (i : I) : I := (1-i.2,1-i.1)

variable [CharP K 2]

theorem sigma_entry (i : I) : (S K).σ (x K i) = x K (flip i) := by
  obtain ⟨i,j⟩ := i
  fin_cases i <;> fin_cases j
  · exact SL2.σ_a K
  · exact SL2.σ_b K
  · exact SL2.σ_c K
  · exact SL2.σ_e K

theorem sigma_mem (z : B K) : (S K).σ (incl K z) ∈ even K := by
  induction z using q_induction K with
  | gen i j => rw [incl_q,map_mul,sigma_entry,sigma_entry]; exact q_mem K _ _
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes]; exact (even K).algebraMap_mem _
  | add a b ha hb => rw [map_add,map_add]; exact (even K).add_mem ha hb
  | mul a b ha hb => rw [map_mul,map_mul]; exact (even K).mul_mem ha hb

def sigma : B K →ₐ[K] B K := ((S K).σ.comp (incl K)).codRestrict _ (sigma_mem K)

def group : AffineGroup K (B K) :=
  hopfSub (S K) (incl K) (incl_injective K) (delta K) (sigma K) (incl_delta K) (fun _ => rfl)

def projection : (S K).Hom (group K) := AffineGroup.Hom.ofComul (incl K) (incl_delta K)

theorem projection_pull : (projection K).pull = incl K := rfl

theorem delta_q (i j : I) : (group K).Δ (q K i j) = four K i j :=
  tensor_injective (incl_injective K) (incl_injective K)
    ((incl_delta K (q K i j)).symm.trans (delta_four K i j))

theorem sigma_q (i j : I) : (group K).σ (q K i j) = q K (flip i) (flip j) := by
  apply incl_injective K
  change (S K).σ (incl K (q K i j)) = _
  rw [incl_q,map_mul,sigma_entry,sigma_entry,incl_q]

theorem counit_q (i j : I) : (group K).ε (q K i j) = (S K).ε (x K i) * (S K).ε (x K j) :=
  map_mul (S K).ε (x K i) (x K j)

end
end CharTwo.PGL2
