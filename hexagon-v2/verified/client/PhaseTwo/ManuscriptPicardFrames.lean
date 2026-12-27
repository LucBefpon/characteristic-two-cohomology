import PhaseTwo.ManuscriptPicardProjection

/-!
# Descent of a line for each character

The universal difference on the fiber product gives a finite expression
for the pullback of any function on the kernel. Two projections put this
expression in the desired pair of opposite weight spaces.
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

variable (M : Action N A)

def Free : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (g : A →ₐ[K] T) (z z' : N.Point T),
    M.act z g = M.act z' g → z = z'

def Difference : Prop :=
  ∀ b : B, ∃ (ι : Type) (_ : Fintype ι) (u v : ι → A),
    ∑ i, M.co (u i) * (1 ⊗ₜ[K] v i) = b ⊗ₜ[K] (1:A)

variable {M} {f : R →ₐ[K] A}

theorem difference (ho : M.Over f) (ht : M.Fibers f) (hf : M.Free) : M.Difference := by
  let l : A →ₐ[K] A ⊗[K] A := includeLeft
  let r : A →ₐ[K] A ⊗[K] A := includeRight
  let P := Ideal.span (Set.range (fun c => l (f c) - r (f c)))
  let q := Ideal.Quotient.mkₐ K P
  let h := q.comp l
  let g := q.comp r
  have he (c) : g (f c) = h (f c) := by
    apply Eq.symm
    apply sub_eq_zero.mp
    change q (l (f c)) - q (r (f c)) = 0
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c,rfl⟩)
  obtain ⟨z,hz⟩ := ht _ g h he
  let j : A →ₐ[K] B ⊗[K] A := includeRight
  let p := productMap M.co j
  have hl (a) : p (l a) = M.co a := by
    change productMap M.co j (a ⊗ₜ[K] (1:A)) = _
    rw [productMap_apply_tmul,map_one,mul_one]
  have hr (a) : p (r a) = j a := by
    change productMap M.co j ((1:A) ⊗ₜ[K] a) = _
    rw [productMap_apply_tmul,map_one,one_mul]
  have hP : P ≤ RingHom.ker p.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c,rfl⟩
    change p (l (f c) - r (f c)) = 0
    rw [map_sub,hl,hr,sub_eq_zero]
    exact ho _ _ _ c
  let φ := Ideal.Quotient.liftₐ P p (fun _ ha => hP ha)
  have hg : φ.comp g = j := AlgHom.ext hr
  have hh : φ.comp h = M.co := AlgHom.ext hl
  let z' : N.Point (B ⊗[K] A) := ⟨includeLeft⟩
  have hz' : Point.extend φ z = z' := by
    apply hf _ j
    rw [← hg,← M.natural,hz,hh,hg]
    rfl
  intro b
  obtain ⟨a,ha⟩ := Ideal.Quotient.mkₐ_surjective K P (z.eval b)
  have hb : p a = b ⊗ₜ[K] (1:A) := by
    change φ (q a) = z'.eval b
    rw [← hz',Point.extend_eval]
    exact congrArg φ ha
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset a
  refine ⟨↥s,inferInstance,fun i => i.val.1,fun i => i.val.2,?_⟩
  refine (Finset.sum_attach s (fun i => M.co i.1 * (1 ⊗ₜ[K] i.2))).trans ?_
  rw [← hb,hs,map_sum]
  exact Finset.sum_congr rfl fun i _ => (productMap_apply_tmul M.co j i.1 i.2).symm

theorem Difference.strong (hd : M.Difference) (m : Mean N) (h : M.Quotient f)
    (e : A →ₐ[K] K) (hs : ScalarUnits K A) (χ : Characters N) :
    (grading h e hs).Strong χ := by
  obtain ⟨ι,_,u,v,he⟩ := hd χ.val.val
  let p i := M.project m χ (u i)
  let q i := M.project m χ⁻¹ (v i)
  have ht : ∑ i, p i * v i = 1 := by
    have h' := congrArg (fun t => CharTwo.slice m.μ ((χ.val.inv ⊗ₜ[K] (1:A)) * t)) he
    rw [Finset.mul_sum,map_sum,tmul_mul_tmul,χ.val.inv_val,one_mul,slice_tmul,m.one,one_smul] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
    rw [← mul_assoc,ManuscriptOrbit.Translation.sliced_mul]
    rfl
  refine ⟨ι,inferInstance,p,q,fun i => M.project_weight _ _ _,fun i => M.project_weight _ _ _,?_⟩
  calc
    _ = ∑ i, M.project m 1 (p i * v i) := Finset.sum_congr rfl fun i _ =>
      (M.project_mul m (M.project_weight m χ (u i)) (v i)).symm
    _ = M.project m 1 1 := by
      rw [← ht]
      simp only [project,map_sum,Finset.mul_sum]
    _ = 1 := M.project_one m

end Action
end PhaseTwo.ManuscriptPicard.Unipotent
