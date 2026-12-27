import PhaseTwo.NormalFieldReductions

/-! # Linear projection onto the squares of a field over a perfect ground field -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}

theorem square_projection (K F : Type) [Field K] [Field F] [Algebra K F] [CharP F 2]
    (h : ∀ k : K, ∃ t : K, t^2 = k) :
    ∃ p : F →ₗ[K] F, (∀ x, p (x^2) = x^2) ∧
      (∀ x y, p (x * y^2) = p x * y^2) ∧ ∀ x, ∃ y : F, y^2 = p x := by
  let S := (frobenius F 2).fieldRange
  let i := Algebra.linearMap (↥S) F
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (↥S) F).injective)
  let q := i.comp r
  have hmul (x y : F) : q (x * y^2) = q x * y^2 := by
    let s : S := ⟨y^2,RingHom.mem_fieldRange.mpr ⟨y,rfl⟩⟩
    have hs (t : F) : s • t = t * y^2 := (mul_comm _ _ : y^2 * t = _)
    rw [← hs,← hs,map_smul]
  let p : F →ₗ[K] F := {
    toFun := q
    map_add' := map_add q
    map_smul' := by
      intro c x
      obtain ⟨k,rfl⟩ := h c
      simp only [RingHom.id_apply,Algebra.smul_def,map_pow]
      rw [mul_comm,hmul,mul_comm] }
  refine ⟨p,?_,hmul,fun x => RingHom.mem_fieldRange.mp (r x).property⟩
  intro x
  let s : S := ⟨x^2,RingHom.mem_fieldRange.mpr ⟨x,rfl⟩⟩
  exact congrArg i (DFunLike.congr_fun hr s)

def change (p : B →ₗ[K] C) : U →ₗ[L] W :=
  hc.equiv.toLinearMap.comp ((p.baseChange L).comp hb.equiv.symm.toLinearMap)

theorem change_apply (p : B →ₗ[K] C) (x : B) : change hb hc p (f x) = g (p x) := by
  change hc.equiv (p.baseChange L (hb.equiv.symm (f x))) = _
  rw [← hb.equiv_one,hb.equiv.symm_apply_apply,LinearMap.baseChange_tmul,hc.equiv_one]

theorem change_part (p : B →ₗ[K] C) (u : L →ₗ[K] K) (x : U) :
    hc.part u (change hb hc p x) = p (hb.part u x) := by
  obtain ⟨s,hs⟩ := hb.expand x
  rw [← hs,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul,change_apply,hc.part_smul,hb.part_smul,map_smul]


theorem change_mul [CharP U 2] (p : B →ₗ[K] C)
    (hp : ∀ x y, p (x * y^2) = p x * i (y^2))
    (he : ∀ b, j (f b) = g (i b)) (x y : U) :
    change hb hc p (x * y^2) = change hb hc p x * j (y^2) := by
  have h (t : B) : change hb hc p (x * (f t)^2) =
      change hb hc p x * j ((f t)^2) := by
    obtain ⟨s,hs⟩ := hb.expand x
    rw [← hs,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc,← map_pow,← map_mul,map_smul,change_apply,hp,map_mul,map_smul,
      change_apply,smul_mul_assoc,he]
  obtain ⟨t,rfl⟩ := hb.equiv.surjective y
  induction t using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add,CharTwo.add_sq,mul_add,map_add,map_add,mul_add,hy,hz]
  | tmul c t =>
    rw [hb.equiv_tmul,smul_pow,mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]

theorem change_fixed [CharP U 2] [IsDomain W] (p : B →ₗ[K] C)
    (hp : ∀ x y, p (x * y^2) = p x * i (y^2)) (h₁ : p 1 = 1)
    (he : ∀ b, j (f b) = g (i b)) (hj : Function.Injective j)
    {x y z : U} (hy : y ≠ 0) (h : x * y^2 = z^2) :
    change hb hc p x = j x := by
  have ht : change hb hc p 1 = 1 := by
    rw [← map_one f,change_apply,h₁,map_one]
  have h₀ := change_mul hb hc p hp he 1 z
  rw [one_mul,ht,one_mul] at h₀
  let := hj.isDomain j
  apply mul_right_cancel₀ ((map_ne_zero_iff _ hj).mpr (pow_ne_zero 2 hy))
  rw [← change_mul hb hc p hp he,← map_mul,h,h₀]

end PhaseTwo.NormalField
