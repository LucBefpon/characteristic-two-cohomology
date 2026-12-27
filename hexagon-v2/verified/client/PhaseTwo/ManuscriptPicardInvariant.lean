import PhaseTwo.ManuscriptPicardUMotion

/-!
# Invariance of the descent cocycle

Parallel transport intertwines the given action and its pullback on the
two factors. Cancellation against a finite frame places every tensor
coefficient among the functions invariant under polynomial paths.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B R T D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] [CommRing D] [Algebra K D]
    {N : AffineGroup K B}

namespace Action

variable {ι κ τ : Type} [Fintype τ] {M : Action N A} {f : R →ₐ[K] A}
    {u : ι → A} {v : κ → A} {x : τ → ι} {y : τ → κ}

theorem compare_ratios (g j : A →ₐ[K] T) (p : T) (w : Tˣ)
    (ht : ∑ i, u (x i)*v (y i) = 1)
    (he : ∀ i k, (p * g (u i)) * (w.inv * j (v k)) = g (u i) * j (v k)) :
    p = w.val := by
  have hg : ∑ i, g (u (x i)) * g (v (y i)) = 1 := by
    simp only [← map_mul,← map_sum,ht,map_one]
  have hj : ∑ i, j (v (y i)) * j (u (x i)) = 1 := by
    simp only [mul_comm (j (v _)),← map_mul,← map_sum,ht,map_one]
  refine cancel_frame (x := x) (y := y) (u := fun i => g (u i)) (v := fun k => g (v k))
    hg (fun i => ?_)
  refine cancel_frame (x := y) (y := x) (u := fun k => j (v k)) (v := fun i => j (u i))
    hj (fun k => ?_)
  have h := congrArg (w.val * ·) (he i k)
  rwa [mul_left_comm w.val,← mul_assoc w.val w.inv,w.val_inv,one_mul,← mul_assoc w.val] at h

variable [IsDomain (L ⊗[K] A)] [IsDomain (L ⊗[K] R)] [IsIntegrallyClosed (L ⊗[K] R)]

theorem Motion.transport (m : M.Motion f L) (hf : Function.Injective f)
    (ht : ∑ i, u (x i) * v (y i) = 1) (he : ∀ i j, ∃ r, f r = u i * v j)
    (i : ι) (j : κ) : ∃ r, baseMap L f r = m.q (up (K := K) L (u i)) * up (K := K) L (v j) := by
  have ht' : ∑ i, up (K := K) L (u (x i)) * up (K := K) L (v (y i)) = 1 := by
    simp only [← map_mul,← map_sum,ht,map_one]
  have he' (i j) : ∃ r, (baseMap L f).toRingHom r = up (K := K) L (u i) * up (K := K) L (v j) := by
    obtain ⟨c,hc⟩ := he i j
    exact ⟨up (K := K) L c,(baseMap_up (K := K) L f c).trans (by rw [hc,map_mul])⟩
  obtain ⟨r,hr⟩ := Unipotent.transport (f := (baseMap L f).toRingHom)
    (baseMap_injective L hf) m.P m.Q m.zero m.over
    (x := x) (y := y) (u := fun i => up (K := K) L (u i)) (v := fun j => up (K := K) L (v j))
    ht' he' i j
  exact ⟨r,by rw [m.one] at hr; exact hr⟩

theorem Cocycle.invariant (d : M.Cocycle u v) (m : M.Motion f L)
    (hf : Function.Injective f) (ho : M.Over f)
    (ht : ∑ i, u (x i) * v (y i) = 1) (he : ∀ i j, ∃ r, f r = u i * v j) :
    rightMap B m.q (rightMap B (up L) d.w.val) = rightMap B (up L) d.w.val := by
  let z : N.Point (B ⊗[K] (L ⊗[K] A)) := ⟨includeLeft⟩
  let g : L ⊗[K] A →ₐ[K] B ⊗[K] (L ⊗[K] A) := includeRight
  let w := Units.map (rightMap B (up (K := K) (A := A) L)).toMonoidHom d.w
  refine compare_ratios (g.comp (m.q.comp (up L))) (g.comp (up L)) _ w ht (fun i j => ?_)
  obtain ⟨r,hr⟩ := m.transport hf ht he i j
  have h := M.expand_over ho z g r
  rw [hr,map_mul,map_mul,m.co,M.expand_up] at h
  have h' : M.act z (g.comp (up L)) (v j) = rightMap B (up L) (M.co (v j)) :=
    M.expanded_co (up L) (v j)
  rw [h',d.left,d.right,map_mul,map_mul,map_mul,rightMap_tmul,rightMap_tmul,rightMap_tmul] at h
  exact h

theorem Cocycle.fixed_slice (d : M.Cocycle u v) (m : M.Motion f L)
    (hf : Function.Injective f) (ho : M.Over f)
    (ht : ∑ i, u (x i) * v (y i) = 1) (he : ∀ i j, ∃ r, f r = u i * v j)
    (μ : B →ₗ[K] K) :
    m.q (up (K := K) L (CharTwo.slice μ d.w.val)) = up (K := K) L (CharTwo.slice μ d.w.val) := by
  rw [← rightMap_slice,← rightMap_slice,d.invariant m hf ho ht he]

/-- Conjugation by the split group will be used to discharge this condition. -/
def DenseMotions (M : Action N A) (f : R →ₐ[K] A) (L : Type) [Field L] [Algebra K L] : Prop :=
  ∀ a : A, (∀ m : M.Motion f L, m.q (up (K := K) L a) = up (K := K) L a) → ∃ c : K, a = algebraMap K A c

theorem weights_of_frame (e : A →ₐ[K] K) (hd : M.DenseMotions f L)
    (hf : Function.Injective f) (ho : M.Over f)
    (ht : ∑ i, u (x i) * v (y i) = 1) (he : ∀ i j, ∃ r, f r = u i * v j) :
    ∃ χ : Characters N, (∀ i, M.Weight χ (u i)) ∧ ∀ j, M.Weight χ⁻¹ (v j) := by
  obtain ⟨d⟩ := cocycle ho ht he
  exact d.character e ht (fun μ => hd _ (fun m => d.fixed_slice m hf ho ht he μ))

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
