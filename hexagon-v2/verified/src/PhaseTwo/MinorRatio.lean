import PhaseTwo.MinorLaw
import CharTwo.SmoothNormal

/-!
# Ratios of right translates that are powers in the function field

The condition is a subgroup condition. Normality clears the denominator
globally in the product of a translate by the appropriate power.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b lam : F.P} {f : A}

variable {x y z : A} {n : ℕ}

def Ratio (n : ℕ) (x y : A) : Prop :=
  ∃ v w : A, w ≠ 0 ∧ w^n * y = v^n * x

variable [IsDomain A]

theorem Ratio.refl (x : A) (n : ℕ) : Ratio n x x := ⟨1,1,one_ne_zero,rfl⟩

theorem Ratio.trans (h : Ratio n x y) (k : Ratio n y z) : Ratio n x z := by
  obtain ⟨a,b,hb,e⟩ := h
  obtain ⟨c,d,hd,t⟩ := k
  refine ⟨c*a,b*d,mul_ne_zero hb hd,?_⟩
  rw [mul_pow,mul_pow,mul_assoc,t,mul_left_comm,e,mul_assoc]

theorem Ratio.symm (hn : 0 < n) (hy : y ≠ 0) (h : Ratio n x y) : Ratio n y x := by
  obtain ⟨a,b,hb,e⟩ := h
  refine ⟨b,a,?_,e.symm⟩
  intro ha
  rw [ha,zero_pow hn.ne',zero_mul] at e
  exact mul_ne_zero (pow_ne_zero _ hb) hy e

omit [IsDomain A] in
theorem right_ne (g : G.Point K) (hf : f ≠ 0) : G.rightPull g f ≠ 0 := by
  intro h
  have e := congrArg (G.rightPull g⁻¹) h
  rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply,map_zero] at e
  exact hf e

omit [IsDomain A] in
theorem Ratio.shift (g : G.Point K) (h : Ratio n x y) :
    Ratio n (G.rightPull g x) (G.rightPull g y) := by
  obtain ⟨a,b,hb,e⟩ := h
  exact ⟨G.rightPull g a,_,right_ne g hb,by
    rw [← map_pow,← map_mul,e,map_mul,map_pow]⟩

def preserving (G : AffineGroup K A) (hf : f ≠ 0) (hn : 0 < n) : Subgroup (G.Point K) where
  carrier := {g | Ratio n f (G.rightPull g f)}
  one_mem' := by rw [Set.mem_ofPred_eq,rightPull_one]; exact Ratio.refl f n
  mul_mem' := by
    intro g h hg hh
    rw [Set.mem_ofPred_eq,rightPull_mul,AlgHom.comp_apply]
    exact Ratio.trans hg (Ratio.shift g hh)
  inv_mem' := by
    intro g hg
    have h := Ratio.shift g⁻¹ (Ratio.symm hn (right_ne g hf) hg)
    rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply] at h
    exact h

theorem Ratio.clear [IsIntegrallyClosed A] (hn : 0 < n) (h : Ratio n x y) :
    ∃ a, y * x^(n-1) = a^n := by
  obtain ⟨a,b,hb,e⟩ := h
  have hpow : b^n * (y * x^(n-1)) = (a*x)^n := by
    rw [← mul_assoc,e,mul_assoc,← pow_succ',Nat.sub_add_cancel hn,mul_pow]
  have hd : b^n ∣ (a*x)^n := ⟨_,hpow.symm⟩
  obtain ⟨c,hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hn.ne').mp hd
  rw [hc,mul_pow] at hpow
  exact ⟨c,mul_left_cancel₀ (pow_ne_zero n hb) hpow⟩

end
end PhaseTwo.Minor
