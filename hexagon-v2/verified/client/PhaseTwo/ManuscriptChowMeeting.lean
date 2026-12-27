import PhaseTwo.ManuscriptChowFinite
import PhaseTwo.ManuscriptChowFace

/-!
# Translating an entire rational equivalence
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

variable {r : R →ₐ[F] A} {t : A} {I : Ideal R} {c : F}

theorem meet_gen (hg : Generated F r t) (z : R →ₐ[F] F) (q : A ⊗[F] D →ₐ[F] B)
    (ho : Over (m.projection r) z q) (hq : Function.Surjective q) :
    Generated F (q.comp includeRight) ((q.comp includeLeft) t) := by
  intro U ht hu y
  let d : D →ₐ[F] B := q.comp includeRight
  let v : A →ₐ[F] B := q.comp includeLeft
  have hv (x : A) : v x ∈ U := hg (U.comap v) ht (fun a =>
    show (v.comp r) a ∈ U by
      rw [(show v.comp r = d.comp (m.translated z) from (m.over_iff _ _ _).mp ho)]
      exact hu _) x
  obtain ⟨x,rfl⟩ := hq y
  induction x using TensorProduct.inductionOn with
  | add _ _ h g => rw [map_add]; exact U.add_mem h g
  | tmul a b =>
    rw [show a ⊗ₜ[F] b = (a ⊗ₜ[F] (1 : D)) * ((1 : A) ⊗ₜ[F] b) by
      rw [tmul_mul_tmul,mul_one,one_mul],map_mul]
    exact U.mul_mem (hv a) (hu b)

theorem meet_face (e : EndAt r t c I) (z : R →ₐ[F] F) (q : A ⊗[F] D →ₐ[F] B)
    (ho : Over (m.projection r) z q)
    (hq : RingHom.ker q = fiberIdeal (m.projection r) z) (hs : Function.Surjective q) :
    Equation (q.comp includeRight) ((q.comp includeLeft) t) c (m.pulled I z) := by
  let J := m.pulled I z
  let d := Ideal.Quotient.mkₐ F J
  let v := q.comp (includeLeft : A →ₐ[F] A ⊗[F] D)
  let w := q.comp (includeRight : D →ₐ[F] A ⊗[F] D)
  obtain ⟨l,hl,he⟩ := e.eqn.lift e.onto (d.comp (m.translated z)) (fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let g := Algebra.TensorProduct.lift l d (fun _ _ => Commute.all _ _)
  have gl : g.comp includeLeft = l := by
    apply AlgHom.ext
    intro x
    change g (x ⊗ₜ[F] 1) = l x
    simp only [g,lift_tmul,map_one,mul_one]
  have gr : g.comp includeRight = d := by
    apply AlgHom.ext
    intro x
    change g (1 ⊗ₜ[F] x) = d x
    simp only [g,lift_tmul,map_one,one_mul]
  have hqg : RingHom.ker q ≤ RingHom.ker g := by
    rw [hq,← over_kernel,m.over_iff,gl,gr,he]
  let f := AlgHom.liftOfSurjective q hs g hqg
  have hf : f.comp q = g := AlgHom.liftOfSurjective_comp q hs g hqg
  have fl : f.comp v = l := by unfold v; rw [← AlgHom.comp_assoc,hf,gl]
  have fr : f.comp w = d := by unfold w; rw [← AlgHom.comp_assoc,hf,gr]
  refine recognize ?_ f ?_ fr
  · intro C _ _ p hp
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change p (w (m.translated z x)) = 0
    have hv : v (r x) = w (m.translated z x) := DFunLike.congr_fun ((m.over_iff _ _ _).mp ho) x
    obtain ⟨b,hb⟩ := (e.ker _).mp hx
    rw [← hv,hb,map_mul,map_delta,map_mul,show p (delta (v t) c) = 0 from hp,zero_mul]
  change f (delta (v t) c) = 0
  rw [← map_delta,← AlgHom.comp_apply,fl,hl]

end Motion

end
end PhaseTwo.ManuscriptChow
