import PhaseTwo.MultiplicityEqual

/-!
# Multiplication on finite quotients

A cut by one element gives an exact colength identity with the
ideal quotient. We use it both for products and for a regular
element modulo a prime.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

def colength (K : Type) [Field K] [Algebra K R] (I : Ideal R) : ℤ :=
  finrank K (R ⧸ I)

theorem colength_anti (K : Type) [Field K] [Algebra K R]
    [Module.Finite K (R ⧸ I)] (h : I ≤ J) : colength K J ≤ colength K I := by
  apply Int.ofNat_le.mpr
  exact LinearMap.finrank_le_finrank_of_surjective
    (show Function.Surjective (Ideal.Quotient.factorₐ K h).toLinearMap from
      Ideal.Quotient.factor_surjective h)

theorem colon_mem_iff : b ∈ I.colon {a} ↔ a * b ∈ I := by
  simp only [Submodule.mem_colon,Set.mem_singleton_iff,forall_eq,smul_eq_mul,mul_comm]

theorem colength_cut (K : Type) [Field K] [Algebra K R] (I : Ideal R) (a : R)
    [Module.Finite K (R ⧸ I)] :
    colength K I = colength K (I ⊔ Ideal.span {a}) + colength K (I.colon {a}) := by
  let f := (Ideal.Quotient.factorₐ K (show I ≤ I ⊔ Ideal.span {a} from le_sup_left)).toLinearMap
  let g := (Ideal.Quotient.mkₐ K I).toLinearMap.comp (LinearMap.mulLeft K a)
  let h := (Ideal.Quotient.mkₐ K (I.colon {a})).toLinearMap
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective le_sup_left
  have hh : Function.Surjective h := Ideal.Quotient.mkₐ_surjective K _
  have hg : g.range = f.ker := by
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (show a*x ∈ I ⊔ Ideal.span {a} from
          Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x,rfl⟩))
    intro hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I z
    have hx : x ∈ I ⊔ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨y,hy,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp ht
    refine ⟨w,?_⟩
    have hy' : Ideal.Quotient.mkₐ K I y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [map_add,hy',zero_add]
    rfl
  have hk : g.ker = h.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change Ideal.Quotient.mk I (a*x) = 0 ↔ Ideal.Quotient.mk (I.colon {a}) x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,colon_mem_iff]
  have he := (g.quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans h.quotKerEquivRange
  have hr := he.finrank_eq
  rw [hg,LinearMap.range_eq_top_of_surjective _ hh,finrank_top] at hr
  have eq := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ hf,finrank_top,hr] at eq
  unfold colength
  omega

end
end PhaseTwo.Multiplicity
