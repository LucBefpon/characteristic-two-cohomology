import PhaseTwo.ManuscriptEarlyStabilizerVariation
import PhaseTwo.ManuscriptEarlyStabilizerSlice

/-! # First-order variation of the ordered product of positive parameters -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.Geometric CharTwo.PhaseTwo.AC Polynomial

theorem poly_linear {I : Ideal R} {ℓ : Module.Dual K R} {x : R}
    (hℓ : ∀ q ∈ I ^ 2, ℓ q = 0) (hx : x ∈ I) (P : K[X]) :
    ℓ (aeval x P - algebraMap K R (P.coeff 0)) = ℓ x * P.coeff 1 := by
  have hd : X^2 ∣ P - C (P.coeff 0) - X * C (P.coeff 1) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
  obtain ⟨Q,hQ⟩ := hd
  have h := congrArg (aeval x) hQ
  rw [map_sub,map_sub,map_mul,map_mul,map_pow,aeval_X,aeval_C,aeval_C] at h
  have hz : ℓ (x^2 * aeval x Q) = 0 :=
    hℓ _ ((I^2).mul_mem_right _ (Ideal.pow_mem_pow hx _))
  rw [← h,map_sub,sub_eq_zero,slice_mul] at hz
  exact hz

variable [CharP K 2] [IsAlgClosed K]

theorem root_delta {I : Ideal R} {ℓ : Module.Dual K R} {x : R}
    (hℓ : ∀ q ∈ I ^ 2, ℓ q = 0) (hx : x ∈ I) {a : F.P} (p : F.Parameter a) (b : A) :
    delta ℓ (rootElement p x) b = ℓ x * p.vector.val.lin b := by
  have hc : (p.path.eval b).coeff 0 = G.ε b := by
    rw [coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.path_at,p.zero,
      Point.one_eval,Algebra.algebraMap_self_apply]
  rw [delta_apply,Point.one_eval,← hc,p.vector_apply]
  exact poly_linear hℓ hx _

omit [CharP K 2] in
theorem root_reduce {I : Ideal R} {x : R} (hx : x ∈ I) {a : F.P} (p : F.Parameter a) :
    reduce I (rootElement p x) = 1 := by
  have h : rootElement p (0 : K) = 1 := by rw [rootElement_k,p.zero]
  have h0 := congrArg (Point.extend (Algebra.ofId K (R ⧸ I))) h
  rw [rootElement_map,map_zero,map_one] at h0
  rw [reduce,rootElement_map,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx,h0]

theorem upper_delta {I : Ideal R} {ℓ : Module.Dual K R}
    (hℓ : ∀ q ∈ I ^ 2, ℓ q = 0) (r : d.CascadeParameters)
    {c : ↥d.cascade → R} (hc : ∀ i, c i ∈ I) (a : A) :
    delta ℓ (upper r c) a = ∑ i, ℓ (c i) * (r.root i).plus.vector.val.lin a := by
  let x (i : ↥d.cascade) := rootElement (r.root i).plus (c i)
  let D (i : ↥d.cascade) := ℓ (c i) * (r.root i).plus.vector.val.lin a
  have he (l : List d.cascade) :
      reduce I (l.map x).prod = 1 ∧ delta ℓ (l.map x).prod a = (l.map D).sum := by
    induction l with
    | nil => exact ⟨map_one _,by rw [List.map_nil,List.prod_nil,List.map_nil,List.sum_nil,
        delta_one,LinearMap.zero_apply]⟩
    | cons i l ih =>
      have hi : reduce I (x i) = 1 := root_reduce (hc i) _
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      refine ⟨by rw [map_mul,hi,ih.1,mul_one],?_⟩
      rw [delta_mul hi hℓ ih.1,LinearMap.add_apply,ih.2,root_delta hℓ (hc i)]
  have h := (he d.order).2
  rw [← List.sum_toFinset _ (d.ordered_nodup d.ordered),d.order_finset,Finset.attach_eq_univ] at h
  exact h

end
end PhaseTwo.Manuscript.Stabilizer
