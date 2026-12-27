import PhaseTwo.ManuscriptChowProduct
import PhaseTwo.ManuscriptChowPrime

/-!
# The dimension bound for arbitrary products, including nilpotents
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

open Algebra Algebra.TensorProduct
variable [Algebra F A] [Algebra F B] [Algebra F R]

theorem factor_quotient (q : A ⊗[F] B →ₐ[F] R) (hq : Function.Surjective q) :
    ∃ f : (q.comp includeLeft).range ⊗[F] B →ₐ[F] R, Function.Surjective f := by
  let i : A →ₐ[F] R := q.comp includeLeft
  let j : B →ₐ[F] R := q.comp includeRight
  let v := Algebra.TensorProduct.lift i.range.val j (fun _ _ => Commute.all _ _)
  let u := Algebra.TensorProduct.map i.rangeRestrict (AlgHom.id F B)
  have he : v.comp u = q := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change v (u (a ⊗ₜ[F] 1)) = _
      simp only [u,map_tmul,map_one,v,lift_tmul,mul_one]
      rfl
    · apply AlgHom.ext
      intro b
      change v (u (1 ⊗ₜ[F] b)) = _
      simp only [u,map_tmul,map_one,v,lift_tmul,one_mul,AlgHom.id_apply]
      rfl
  refine ⟨v,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq y
  exact ⟨u x,DFunLike.congr_fun he x⟩

theorem tensor_finiteType [Algebra.FiniteType F A] [Algebra.FiniteType F B] :
    Algebra.FiniteType F (A ⊗[F] B) :=
  Algebra.FiniteType.trans (S := A) inferInstance (Algebra.FiniteType.baseChange A)

theorem product_upper [Algebra.FiniteType F A] [Algebra.FiniteType F B]
    (hB : ∀ (C : Type) [CommRing C] [Algebra F C] [IsDomain C],
      trdeg F (C ⊗[F] B) = trdeg F C + 3) :
    trdeg F (A ⊗[F] B) ≤ trdeg F A + 3 := by
  let V := A ⊗[F] B
  rcases subsingleton_or_nontrivial V with h|h
  · have hz : ¬Function.Injective (algebraMap F (A ⊗[F] B)) := fun hi =>
      zero_ne_one (hi (Subsingleton.elim _ _))
    rw [trdeg_eq_zero_of_not_injective hz]
    exact zero_le
  let : Algebra.FiniteType F V := tensor_finiteType
  obtain ⟨P,hP,_,hd⟩ := top_component (A := V) F
  let q : A ⊗[F] B →ₐ[F] (V ⧸ P) := Ideal.Quotient.mkₐ F P
  let i : A →ₐ[F] (V ⧸ P) := q.comp includeLeft
  obtain ⟨f,hf⟩ := factor_quotient (A := A) (B := B) (R := V ⧸ P) q
    (Ideal.Quotient.mkₐ_surjective _ _)
  refine hd.trans ((trdeg_le_of_surjective f hf).trans ?_)
  change trdeg F (i.range ⊗[F] B) ≤ _
  rw [hB i.range]
  exact add_le_add_left (trdeg_le_of_surjective i.rangeRestrict i.rangeRestrict_surjective) _

theorem product_le [CharP F 2] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (A : Type) [CommRing A] [Algebra F A] [Algebra.FiniteType F A] :
    trdeg F (A ⊗[F] Three a b) ≤ trdeg F A + 3 :=
  product_upper (F := F) (A := A) (B := Three a b) (fun C _ _ _ => (product_dim C ha hb).2)

end
end PhaseTwo.ManuscriptChow
