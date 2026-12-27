import PhaseTwo.ManuscriptChowClosed
import PhaseTwo.ManuscriptChowNear

/-!
# Transcendence degree of components through either of two finite fibers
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

variable [Algebra F R] [Algebra F A]

open Algebra

def FiniteAt (F : Type) [Field F] [Algebra F A] (d : A) :=
  ∀ {B : Type} [CommRing B] [Algebra F B] (q : A →ₐ[F] B),
    Function.Surjective q → q d = 0 → Module.Finite F B

theorem EndAt.finite {r : R →ₐ[F] A} {t : A} {c : F} {I : Ideal R}
    (e : EndAt r t c I) [Module.Finite F (R ⧸ I)] :
    FiniteAt F (delta t c) := by
  intro B _ _ q hq hd
  let f : (R ⧸ I) →ₐ[F] B := Ideal.Quotient.liftₐ I (q.comp r) (by
    intro x hx
    obtain ⟨y,hy⟩ := (e.ker x).mp hx
    change q (r x) = 0
    rw [hy,map_mul,hd,zero_mul])
  apply Module.Finite.of_surjective f.toLinearMap
  intro b
  obtain ⟨a,rfl⟩ := hq b
  obtain ⟨x,y,hy⟩ := e.onto a
  refine ⟨Ideal.Quotient.mk I x,?_⟩
  change q (r x) = q a
  apply Eq.symm
  rw [← sub_eq_zero,← map_sub,hy,map_mul,hd,zero_mul]

theorem FiniteAt.quot {d : A} (h : FiniteAt F d)
    [Algebra F B] (f : A →ₐ[F] B) (hf : Function.Surjective f) :
    FiniteAt F (f d) := by
  intro C _ _ q hq he
  exact h (q.comp f) (hq.comp hf) he

theorem FiniteAt.maximal {d : A} (h : FiniteAt F d)
    (P : Ideal A) [P.IsPrime] (hp : d ∈ P) : P.IsMaximal := by
  let : Module.Finite F (A ⧸ P) := h (Ideal.Quotient.mkₐ F P) (Ideal.Quotient.mkₐ_surjective _ _)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  exact Ideal.Quotient.maximal_of_isField P (isField_of_isIntegral_of_isField'
    (R := F) (Field.toIsField F))

theorem FiniteAt.dim [IsDomain A] [Algebra.FiniteType F A] {d : A}
    (h : FiniteAt F d) (hne : ¬IsUnit d) : trdeg F A ≤ 1 := by
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal (Ideal.span {d})
    (mt Ideal.span_singleton_eq_top.mp hne)
  have hi : Isolated (A := A) M ([d] : List A) := by
    refine ⟨?_,?_⟩
    · simpa using (show d ∈ M from hm (Ideal.subset_span (Set.mem_singleton d)))
    intro P hP hlt hp
    exact hlt.ne ((h.maximal P (hp d (by simp))).eq_of_le hM.ne_top hlt.le)
  simpa using local_bound F hi

end
end PhaseTwo.ManuscriptChow
