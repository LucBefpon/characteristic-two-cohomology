import PhaseTwo.ManuscriptSpringerTranslate

/-!
# Detecting dominance from a dense orbit and the equation count
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open MvPolynomial
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem force_injective [Algebra.FiniteType K B] [IsDomain B] [IsDomain C]
    (v : A →ₐ[K] B) (f : B →ₐ[K] C) (J : Ideal A)
    (hd : ringKrullDim B ≤ ringKrullDim (A ⧸ J))
    (h : RingHom.ker (f.comp v) ≤ J) : Function.Injective f := by
  let I := RingHom.ker f
  let q := Ideal.Quotient.mkₐ K I
  let w := q.comp v
  have hw : RingHom.ker w ≤ J := by
    intro a ha
    apply h
    change v a ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  let := RingHom.ker_isPrime f
  let := RingHom.ker_isPrime w
  have hlt : ringKrullDim B ≤ ringKrullDim (B ⧸ I) := by
    apply hd.trans
    apply (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hw)
      (Ideal.Quotient.factor_surjective hw)).trans
    exact Branch.dim_mono (f := Ideal.Quotient.liftₐ (RingHom.ker w) w (fun _ ha => ha))
      w.toRingHom.kerLift_injective
  have hi : Function.Injective q :=
    by_contra fun hn => (Branch.dim_drop (f := q) (Ideal.Quotient.mkₐ_surjective K _) hn).not_ge hlt
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact hi ((show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha).trans (map_zero q).symm)

variable [Fact p.Prime] [CharP K p]

theorem dense_on_big [IsDomain A] {x : G.Point K} (hd : Incidence.Dense p x)
    {a z : A} (ha : (1 : G.Point K).eval a ≠ 0)
    (h : ∀ g : G.Point K, g.eval a ≠ 0 → (g*x*g⁻¹).eval z = 0) : z ∈ ideal p G := by
  let b := (G.generic * base A x * G.generic⁻¹).eval z
  have he (g : G.Point K) : g.eval b = (g*x*g⁻¹).eval z := by
    unfold b
    rw [← Point.extend_eval,map_mul,map_mul,map_inv,extend_generic,extend_base]
    rfl
  have hz : a*b = 0 := by
    apply IsNilpotent.eq_zero
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro y _
    let g : G.Point K := ⟨y⟩
    change g.eval (a*b) = 0
    rw [map_mul,he]
    by_cases hy : g.eval a = 0
    · exact mul_eq_zero_of_left hy _
    exact mul_eq_zero_of_right _ (h g hy)
  have hb := (mul_eq_zero.mp hz).resolve_left (fun ht => ha (by rw [ht,map_zero]))
  refine Incidence.ideal_of_closed_points (L := K) (hd _ (level z 0) ?_)
  intro g
  change (g*x*g⁻¹).eval z = 0
  rw [← he,hb,map_zero]

end
end PhaseTwo.ManuscriptSpringer
