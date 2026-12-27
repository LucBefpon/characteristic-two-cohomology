import PhaseTwo.MultiplicityLocalLine

/-!
# Jet lengths, tangent dimensions and multiplicity after adjoining a variable
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]
open Polynomial
variable {x : R →ₐ[K] K}

open CharTwo.AffineGroup.OrbitRank

def removeConstant (K : Type) [Field K] [Algebra K R] : R[X] →ₗ[K] R[X] where
  toFun p := p.divX
  map_add' _ _ := divX_add
  map_smul' c p := by
    change (c • p).divX = c • p.divX
    rw [Algebra.smul_def,Algebra.smul_def,Polynomial.algebraMap_apply,divX_C_mul]

theorem line_jets (x : R →ₐ[K] K) (q : ℕ) :
    Nonempty (Jets (line x) q ≃ₗ[K]
      Jets x q × (R[X] ⧸ (RingHom.ker (line x))^q)) := by
  let M := RingHom.ker (line x)
  let g := (Ideal.Quotient.mkₐ K (M^q)).toLinearMap
  let f : R[X] →ₗ[K] Jets x q × (R[X] ⧸ M^q) :=
    ((jet x q).toLinearMap.comp (constant K).toLinearMap).prod (g.comp (removeConstant K))
  have hs : Function.Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨r,rfl⟩ := jet_surj x q a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ b
    refine ⟨X*p + C r,Prod.ext ?_ ?_⟩
    · change jet x q ((X*p + C r).coeff 0) = _
      rw [coeff_add,coeff_X_mul_zero,coeff_C_zero,zero_add]
    change g (X*p + C r).divX = _
    rw [divX_add,div_X,divX_C,add_zero]
    rfl
  have hk : (M^(q+1)).restrictScalars K = f.ker := by
    ext p
    rw [LinearMap.mem_ker,Prod.ext_iff]
    change p ∈ (RingHom.ker (line x))^(q+1) ↔
      jet x q (p.coeff 0) = 0 ∧ Ideal.Quotient.mk (M^q) p.divX = 0
    rw [jet_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hp => ⟨line_order_const hp,line_order_div hp⟩,?_⟩
    rintro ⟨h₁,h₂⟩
    rw [← X_mul_divX_add p]
    exact Ideal.add_mem _ ((line_order_X x p.divX q).mpr h₂) (line_const_order h₁)
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)⟩

variable [Algebra.FiniteType K R]

theorem line_growth (x : R →ₐ[K] K) (q : ℕ) :
    hilbertSamuel K (RingHom.ker (line x)) (q+1) =
      hilbertSamuel K (RingHom.ker x) (q+1) + hilbertSamuel K (RingHom.ker (line x)) q := by
  obtain ⟨e⟩ := line_jets x q
  let := (point_rational x).finite (q+1)
  let := (point_rational (line x)).finite q
  have ht := e.finrank_eq
  rw [Module.finrank_prod] at ht
  unfold hilbertSamuel
  exact (congrArg Int.ofNat ht).trans (Int.natCast_add _ _)

theorem line_dimension (x : R →ₐ[K] K) :
    finrank K (tangentSpace (line x)) = finrank K (tangentSpace x) + 1 := by
  have ht := line_growth x 1
  rw [point_hilbert_two,point_hilbert_two,point_hilbert_one] at ht
  omega

theorem line_multiplicity (x : R →ₐ[K] K) :
    multiplicity K (RingHom.ker (line x)) = multiplicity K (RingHom.ker x) := by
  obtain ⟨d,e,h⟩ := (point_rational x).hasMultiplicity (point_proper x)
  have h' : HasMultiplicity K (RingHom.ker (line x)) (d+1) e := by
    refine ⟨h.1,?_⟩
    have he := (Reaches.shift_iff 1).mpr h.2
    have hd : (fun q => hilbertSamuel K (RingHom.ker (line x)) (q+1) -
        hilbertSamuel K (RingHom.ker (line x)) q) =
        fun q => hilbertSamuel K (RingHom.ker x) (q+1) := by
      funext q
      rw [line_growth,add_sub_cancel_right]
    obtain ⟨N,hN⟩ := he
    exact ⟨N,fun n hn => by rw [← diff_derivative,hd]; exact hN n hn⟩
  exact h'.value.trans h.value.symm

end
end PhaseTwo.Multiplicity
