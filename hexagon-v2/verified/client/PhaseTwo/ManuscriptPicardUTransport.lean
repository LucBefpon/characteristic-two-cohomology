import PhaseTwo.ManuscriptPicardTransition

/-!
# Descent of polynomial parallel transport

Pullback along the two projections through a polynomial family yields
a matrix over R[X]. A factorization on the cover whose value at zero is
normalized already descends, since units in a polynomial ring over a
domain are constant. The indexing is enlarged to normalize at the trace
of a frame, without assuming any individual section is nowhere zero.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {R A ι κ τ : Type} [CommRing R] [CommRing A] [IsDomain R] [IsIntegrallyClosed R]
    [IsDomain A] {f : R →+* A} [Fintype τ]
    {U : ι → A[X]} {V : κ → A[X]} {x : τ → ι} {y : τ → κ}

theorem normalized (hf : Function.Injective f)
    (ht : ∑ i, U (x i) * V (y i) = 1) {i₀ : ι} {j₀ : κ}
    (hu : (U i₀).eval 0 = 1) (hv : (V j₀).eval 0 = 1)
    (he : ∀ i j, U i * V j ∈ (mapRingHom f).range) :
    ∀ i, U i ∈ (mapRingHom f).range := by
  choose M hM using (show ∀ i j, ∃ m : R[X], m.map f = U i * V j from he)
  have hp : (M i₀ j₀).eval 0 = 1 := by
    apply hf
    rw [← Polynomial.eval_zero_map f,hM,eval_mul,hu,hv,map_one,mul_one]
  have hr (i j) : M i j₀ * M i₀ j = M i₀ j₀ * M i j := by
    apply Polynomial.map_injective f hf
    simp only [Polynomial.map_mul,hM]
    ring
  obtain ⟨u,v,huv⟩ := factor M hp hr
  have he' (i j) : (u i).map f * (v j).map f = U i * V j := by
    rw [← Polynomial.map_mul,← huv,hM]
  obtain ⟨w,hw,hw'⟩ := unit_ratio (x := x) (y := y) (u := U) (v := V)
    (U := fun i => (u i).map f) (V := fun j => (v j).map f) he' ht
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp w⁻¹.isUnit
  change C a = w.inv at ha
  have e : f ((v j₀).eval 0) = a := by
    rw [← Polynomial.eval_zero_map f,hw',← ha,eval_mul,eval_C,hv,mul_one]
  intro i
  refine ⟨C ((v j₀).eval 0)*u i,?_⟩
  change (C ((v j₀).eval 0)*u i).map f = U i
  rw [Polynomial.map_mul,map_C,e,ha,hw,← mul_assoc,w.inv_val,one_mul]

theorem traced_normalization {σ : Type} [Fintype σ] (hf : Function.Injective f)
    (ht : ∑ i, U (x i) * V (y i) = 1) {m : σ → ι} {n : σ → κ}
    (hu : ∑ i, (U (m i)).eval 0 = 1) (hv : ∑ i, (V (n i)).eval 0 = 1)
    (he : ∀ i j, U i * V j ∈ (mapRingHom f).range) :
    ∀ i, U i ∈ (mapRingHom f).range := by
  let u : Option ι → A[X] := fun o => Option.elim o (∑ i, U (m i)) U
  let v : Option κ → A[X] := fun o => Option.elim o (∑ i, V (n i)) V
  have hu' : (u none).eval 0 = 1 := by
    change (∑ i, U (m i)).eval 0 = 1
    rw [eval_finsetSum,hu]
  have hv' : (v none).eval 0 = 1 := by
    change (∑ i, V (n i)).eval 0 = 1
    rw [eval_finsetSum,hv]
  have h (i j) : u i * V j ∈ (mapRingHom f).range := by
    cases i with
    | some i => exact he i j
    | none =>
      change (∑ i, U (m i)) * V j ∈ _
      rw [Finset.sum_mul]
      exact Subring.sum_mem _ (fun i _ => he (m i) j)
  have h' (i j) : u i * v j ∈ (mapRingHom f).range := by
    cases j with
    | some j => exact h i j
    | none =>
      change u i * (∑ i, V (n i)) ∈ _
      rw [Finset.mul_sum]
      exact Subring.sum_mem _ (fun j _ => h i (n j))
  exact fun i => normalized (x := fun k => some (x k)) (y := fun k => some (y k))
    (U := u) (V := v) hf ht hu' hv' h' (some i)

theorem transport (hf : Function.Injective f) (P : R →+* R[X]) (Q : A →+* A[X])
    (hq : ∀ a, (Q a).eval 0 = a) (hp : ∀ c, (P c).map f = Q (f c))
    {u : ι → A} {v : κ → A} (ht : ∑ i, u (x i) * v (y i) = 1)
    (he : ∀ i j, ∃ c, f c = u i * v j) (i : ι) (j : κ) :
    ∃ c, f c = (Q (u i)).eval 1 * v j := by
  let U (a : ι × κ) := Q (u a.1) * C (v a.2)
  let V (a : ι × κ) := Q (v a.2) * C (u a.1)
  let X' (a : τ × τ) := (x a.1,y a.2)
  let Y' (a : τ × τ) := (x a.2,y a.1)
  let Z (a : τ) := (x a,y a)
  have ht' : ∑ a, U (X' a) * V (Y' a) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a, ∑ b, Q (u (x a) * v (y a)) * C (u (x b) * v (y b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [U,V,X',Y']
        rw [map_mul,C_mul]
        ring
      _ = 1 := by simp only [← Finset.mul_sum,← map_sum,ht,map_one,mul_one]
  have hu : ∑ a, (U (Z a)).eval 0 = 1 := by
    simp only [U,Z,eval_mul,hq,eval_C,ht]
  have hv : ∑ a, (V (Z a)).eval 0 = 1 := by
    simpa only [V,Z,eval_mul,hq,eval_C,mul_comm (v _)] using ht
  have he' (a b) : U a * V b ∈ (mapRingHom f).range := by
    obtain ⟨c,hc⟩ := he a.1 b.2
    obtain ⟨d,hd⟩ := he b.1 a.2
    refine ⟨P c * C d,?_⟩
    change (P c * C d).map f = _
    dsimp only [U,V]
    rw [Polynomial.map_mul,hp,map_C,hc,hd,map_mul,C_mul]
    ring
  obtain ⟨c,hc⟩ := traced_normalization (U := U) (V := V) (x := X') (y := Y')
    (m := Z) (n := Z) hf ht' hu hv he' (i,j)
  change c.map f = Q (u i) * C (v j) at hc
  exact ⟨c.eval 1,by rw [← Polynomial.eval_one_map f,hc,eval_mul,eval_C]⟩

end PhaseTwo.ManuscriptPicard.Unipotent
