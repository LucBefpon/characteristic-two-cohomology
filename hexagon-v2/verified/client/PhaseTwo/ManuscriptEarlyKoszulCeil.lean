import PhaseTwo.ManuscriptEarlyKoszulStride
import PhaseTwo.ManuscriptEarlyKoszulColors

/-! # Residues of shifts on a Veronese subring -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable {M : Parts R B}

def roundUp (p : ℕ) (b : D I) : D I := fun i => -((-b i) / (p:ℤ))

variable {p : ℕ}

omit [Fintype I] in
theorem roundUp_le (hp : 0 < p) : roundUp p b ≤ a ↔ b ≤ p • a := by
  have hh (i : I) : roundUp p b i ≤ a i ↔ b i ≤ (p • a) i := by
    change -((-b i) / (p:ℤ)) ≤ a i ↔ _
    rw [neg_le,Int.le_ediv_iff_mul_le (Nat.cast_pos.mpr hp),neg_mul,neg_le_neg_iff]
    simp [mul_comm]
  exact ⟨fun h i => (hh i).mp (h i),fun h i => (hh i).mpr (h i)⟩

omit [Fintype I] in
theorem roundUp_lower (hp : 0 < p) (hb : 0 ≤ b) : 0 ≤ roundUp p b :=
  (stride_nonneg hp).mp (hb.trans ((roundUp_le hp).mp le_rfl))

omit [Fintype I] in
theorem roundUp_upper (hp : 0 < p) (hb : 0 ≤ b) : roundUp p b ≤ b := by
  apply (roundUp_le hp).mpr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [succ_nsmul]
  exact le_add_of_nonneg_left (nsmul_nonneg hb m)

def residue (p : ℕ) (b : D I) : D I := p • roundUp p b - b

omit [Fintype I] in
theorem residue_nn (hp : 0 < p) (b : D I) : 0 ≤ residue p b :=
  sub_nonneg.mpr ((roundUp_le hp).mp le_rfl)

omit [Fintype I] in
theorem residue_eq (p : ℕ) (a b : D I) :
    residue p b + p • (a-roundUp p b) = p • a - b := by
  rw [residue,smul_sub]
  abel

theorem reg_linear (R : RingParts K A I) (n : ℕ) : Linear R.reg n 0 := by
  intro j _ X Y f _ a ha x hx
  have he : x = fun i => x i • (1:A) := by funext i;simp
  exact he.symm ▸ Basic.mem (Basic.coeff (b := 0) (by rw [map_zero];omega) R.unit
    (by rw [sub_zero];exact hx))

theorem stride_linear (hp : 0 < p) (hM : Linear M n 0) (hs : ∀ j < n, Next R j)
    (hL : ∀ j < n, ∀ (b : D I) (hb : 0 ≤ b),
      Linear ((R.reg.shift b hb).stride hp) j (size b).toNat) :
    Linear (M.stride hp) n 0 := by
  apply stride_linear_aux hp hM hs
  intro j hj s he b hb hb'
  rcases hj.eq_or_lt with rfl | h
  · have hs := he rfl
    subst s
    have hn := size_nonneg hb
    have hz : b = 0 := size_eq hb (by omega)
    subst b
    have hu : (R.reg.shift 0 hb).stride hp = (R.stride hp).reg :=
      Parts.ext fun a => by
        change R (p • a-0) = R (p • a)
        rw [sub_zero]
    rw [hu]
    exact reg_linear _ _
  · intro i hi X Y f hf a ha
    exact hL j h b hb i hi f hf a (by have := size_nonneg hb;omega)

end
end PhaseTwo.Manuscript.Koszul
