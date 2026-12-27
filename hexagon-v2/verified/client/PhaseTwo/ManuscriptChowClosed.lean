import PhaseTwo.ManuscriptChowHeight

/-!
# Pass the local dimension estimate down to imperfect fields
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

open Algebra
variable [Algebra F A] [Algebra F B]

def Isolated (M : Ideal A) (l : List A) :=
  (∀ y ∈ l, y ∈ M) ∧
    ∀ P : Ideal A, P.IsPrime → P < M → (∀ y ∈ l, y ∈ P) → False

theorem lift_height {M : Ideal A} [M.IsMaximal] {l : List A} (h : Isolated M l)
    (E : Type) [Field E] [Algebra F E] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
    [IsDomain B] [Algebra E B] [IsScalarTower F E B] [Algebra.FiniteType E B]
    [Algebra A B] [Algebra.IsIntegral A B]
    (i : A →ₐ[F] B) (he : ∀ x, i x = algebraMap A B x) (hi : Function.Injective i) :
    trdeg F A ≤ l.length := by
  have hb : Ideal.under A (⊥ : Ideal B) ≤ M := by
    intro x hx
    have hz : i x = 0 := (he x).trans hx
    rw [(map_eq_zero_iff i hi).mp hz]
    exact M.zero_mem
  obtain ⟨N,_,hN,hn⟩ := Ideal.exists_ideal_over_prime_of_isIntegral M (⊥ : Ideal B) hb
  let : N.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) N (hn.symm ▸ ‹M.IsMaximal›)
  have hd : trdeg F B = trdeg E B := by
    rw [← trdeg_add_eq F E (A := B),show trdeg F E = 0 from trdeg_eq_zero,zero_add]
  refine (trdeg_le_of_injective i hi).trans (hd.le.trans ?_)
  rw [← List.length_map (f := algebraMap A B) (as := l)]
  refine affine_height E N _ ?_ ?_
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (show x ∈ Ideal.under A N from hn.symm ▸ h.1 x hx)
  · intro P hP hPN hp
    have hh : Ideal.under A P < M := by
      rw [← hn]
      exact Ideal.IsIntegral.under_lt_under hPN
    exact h.2 _ (Ideal.comap_isPrime _ _) hh (fun y hy =>
      hp _ (List.mem_map.mpr ⟨y,hy,rfl⟩))

theorem local_bound (F : Type) [Field F] [Algebra F A] [IsDomain A]
    [Algebra.FiniteType F A] {M : Ideal A} [M.IsMaximal] {l : List A} (h : Isolated M l) :
    trdeg F A ≤ l.length := by
  let E := AlgebraicClosure F
  let D := E ⊗[F] A
  let : Algebra A D := Algebra.TensorProduct.rightAlgebra
  let j : A ⊗[F] E →ₐ[A] D := {
    (Algebra.TensorProduct.comm F A E).toRingHom with
    commutes' := fun a => Algebra.TensorProduct.comm_tmul F a (1 : E) }
  let : Algebra.IsIntegral A D := Algebra.IsIntegral.of_surjective j
    (Algebra.TensorProduct.comm F A E).surjective
  let : Algebra.FiniteType E D := Algebra.FiniteType.baseChange E
  have hinj : Function.Injective (algebraMap A D) := FamilyFields.includeRight_injective F E A
  have hbot : Ideal.under A (⊥ : Ideal D) ≤ ⊥ :=
    fun x hx => (map_eq_zero_iff (algebraMap A D) hinj).mp hx
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal A)
    (⊥ : Ideal D) hbot
  let : Algebra.IsIntegral A (D ⧸ Q) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ A Q)
      (Ideal.Quotient.mkₐ_surjective A Q)
  let i := (Ideal.Quotient.mkₐ F Q).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[F] D)
  refine lift_height h E i (fun _ => rfl) ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : x ∈ Ideal.under A Q := (Ideal.Quotient.eq_zero_iff_mem (I := Q) (a := algebraMap A D x)).mp hx
  rwa [hq,Ideal.mem_bot] at hx'

end
end PhaseTwo.ManuscriptChow
