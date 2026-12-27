import PhaseTwo.ManuscriptChowSpecialize

/-!
# General translates of cycles of codimension three
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

namespace Motion
variable (m : Motion F R D)

def ambient (I : Ideal R) : R →ₐ[F] ((R ⧸ I) ⊗[F] D) :=
  m.projection (Ideal.Quotient.mkₐ F I)

theorem evaluate_incidence (I : Ideal R) (z : R →ₐ[F] F) :
    ∃ q : ((R ⧸ I) ⊗[F] D) →ₐ[F] (D ⧸ m.pulled I z),
      q.comp includeRight = Ideal.Quotient.mkₐ F (m.pulled I z) ∧
      Over (m.ambient I) z q ∧ Function.Surjective q := by
  let p := Ideal.Quotient.mkₐ F (m.pulled I z)
  let g := Ideal.Quotient.liftₐ I (p.comp (m.translated z)) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (m.translated z) hx))
  let q := Algebra.TensorProduct.lift g p (fun _ _ => Commute.all _ _)
  have h : q.comp includeRight = p := by
    apply AlgHom.ext
    intro x
    change q (1 ⊗ₜ[F] x) = p x
    unfold q
    rw [lift_tmul,map_one,one_mul]
  refine ⟨q,h,(m.over_iff _ _ _).mpr ?_,?_⟩
  · rw [h]
    apply AlgHom.ext
    intro x
    change q (Ideal.Quotient.mk I x ⊗ₜ[F] 1) = _
    unfold q
    rw [lift_tmul,map_one,mul_one]
    rfl
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (m.pulled I z) y
  exact ⟨1 ⊗ₜ[F] x,DFunLike.congr_fun h x⟩

theorem pulled_top (z : R →ₐ[F] F) : m.pulled ⊤ z = ⊤ := Ideal.map_top _

variable [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]

def DimensionThree (F D : Type) [Field F] [CommRing D] [Algebra F D] :=
  ∀ (A : Type) [CommRing A] [Algebra F A] [Algebra.FiniteType F A],
    Algebra.trdeg F (A ⊗[F] D) ≤ Algebra.trdeg F A + 3

theorem general_finite (hd : DimensionThree F D) (I : Ideal R)
    (h : (codimThree F R).bound I) : ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 →
      Module.Finite F (D ⧸ m.pulled I z) := by
  rcases h with rfl|h
  · refine ⟨1,one_ne_zero,fun z _ => ?_⟩
    rw [m.pulled_top]
    let : Subsingleton (D ⧸ (⊤ : Ideal D)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  let := tensor_finiteType (F := F) (A := R ⧸ I) (B := D)
  obtain ⟨s,hs,hg⟩ := generic_finite (m.ambient I) ((hd (R ⧸ I)).trans h)
  refine ⟨s,hs,fun z hz => ?_⟩
  obtain ⟨q,_,hq,hsq⟩ := m.evaluate_incidence I z
  exact hg z hz _ q hsq hq

omit [Algebra.FiniteType F D] in
theorem general_empty (hd : DimensionThree F D) (I : Ideal R)
    (h : (codimThree F R).lower I) : ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 →
      m.pulled I z = ⊤ := by
  rcases h with rfl|h
  · exact ⟨1,one_ne_zero,fun z _ => m.pulled_top z⟩
  obtain ⟨s,hs,hg⟩ := generic_empty (m.ambient I) ((hd (R ⧸ I)).trans_lt h)
  refine ⟨s,hs,fun z hz => ?_⟩
  obtain ⟨q,_,hq,_⟩ := m.evaluate_incidence I z
  exact Ideal.Quotient.subsingleton_iff.mp (hg z hz _ q hq)

end Motion

end
end PhaseTwo.ManuscriptChow
